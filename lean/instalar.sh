#!/usr/bin/env bash
# Instala Lean e mathlib nos volumes do contêiner. Roda uma vez só. Não instala nada no Mac.
# Rede ligada apenas nas etapas de download; compilação da ferramenta de cache sem rede.
set -euo pipefail
source "$(dirname "$0")/docker/comum.sh"

docker build --platform linux/arm64 -t "$IMAGEM" "$LEAN_DIR/docker"

roda() { # roda <rede> <ro|rw> <script>
  docker run "${RESTRICOES[@]}" --network "$1" --memory 4g --memory-swap 4g --cpus 6 \
    "${VOLUMES[@]}" -v "$LEAN_DIR:/projeto:$2" -w /projeto "$IMAGEM" bash -euo pipefail -c "$3"
}

echo "== 1. elan e Lean, com conferência de sha256 (rede ligada)"
roda bridge ro '
  mkdir -p ~/.cache/baixados && cd ~/.cache/baixados
  curl -fsSL -o elan.tar.gz https://github.com/leanprover/elan/releases/download/v4.5.0/elan-aarch64-unknown-linux-gnu.tar.gz &
  curl -fsSL -o lean.tar.zst https://github.com/leanprover/lean4/releases/download/v4.37.1/lean-4.37.1-linux_aarch64.tar.zst &
  wait
  sha256sum -c - <<S
bcbd317af7c5b6a14c55cbaa601045f4bd2513ec36ae38cc0764bd894e270695  elan.tar.gz
58a922df91f3ffb084639f0cacc2cf370716c520a41d26c2a4da7e22fc31078f  lean.tar.zst
S'
echo "== 2. instala a partir dos tarballs conferidos (sem rede)"
roda none ro '
  cd ~/.cache/baixados
  tar xzf elan.tar.gz && ./elan-init -y --no-modify-path --default-toolchain none
  T=~/.elan/toolchains/leanprover--lean4---v4.37.1
  if [ ! -x "$T/bin/lean" ]; then
    mkdir -p "$T" && tar --zstd -xf lean.tar.zst -C "$T" --strip-components=1
  fi
  rm -f elan.tar.gz lean.tar.zst elan-init
  cd /projeto && lean --version && lake --version'
echo "== 3. dependências (rede ligada)"
if [ -f "$LEAN_DIR/lake-manifest.json" ]; then
  roda bridge ro 'MATHLIB_NO_CACHE_ON_UPDATE=1 lake env true'
else
  roda bridge rw 'MATHLIB_NO_CACHE_ON_UPDATE=1 lake update'
fi
roda none ro '
  test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf
  grep -q 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf lake-manifest.json
  echo "mathlib no commit esperado"'
echo "== 4. compila a ferramenta de cache da mathlib (sem rede)"
roda none ro 'lake build cache'
echo "== 5. cache oficial da mathlib (rede ligada)"
roda bridge ro 'lake exe cache get && rm -rf ~/.cache/mathlib/*.ltar && du -sh .lake'
echo "Pronto. Use lean/no-conteiner.sh a partir de agora."
