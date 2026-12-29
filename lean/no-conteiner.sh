#!/usr/bin/env bash
# Roda um comando no contêiner do projeto Lean, sem rede e com a pasta lean/ só para leitura.
#
#   lean/no-conteiner.sh lake env lean Hardness/Convex.lean   # confere um arquivo
#   lean/no-conteiner.sh lake build Hardness.Convex           # compila e guarda o .olean
#
# Só os volumes (.lake, .elan, cache) aceitam escrita. Rascunhos: lean/rascunho/ (fora do git).
# No máximo VAGAS comandos ao mesmo tempo; os demais esperam. A vaga é o nome do contêiner,
# então some sozinha quando ele termina, mesmo se morrer.
# Códigos de saída: o do comando; 137 = faltou MEMÓRIA; 124 = passou do TEMPO.
set -uo pipefail
source "$(dirname "${BASH_SOURCE[0]}")/docker/comum.sh"

VAGAS=3
MEMORIA=2000m   # medido em 27/12: 6,4 GB livres no Docker; um arquivo típico usa cerca de 1,1 GB
LIMITE_S="${LIMITE_S:-1500}"

[ $# -gt 0 ] || { sed -n '2,11p' "${BASH_SOURCE[0]}"; exit 2; }

DENTRO='
timeout -k 5 "$LIMITE_S" "$@"; rc=$?
mortos=$(awk "/^oom_kill /{print \$2}" /sys/fs/cgroup/memory.events 2>/dev/null || echo 0)
if [ "${mortos:-0}" -gt 0 ]; then
  echo "*** FALTOU MEMÓRIA: o sistema matou $mortos processo(s) no limite do contêiner. NÃO é erro de prova. ***" >&2
  exit 137
fi
if [ $rc -eq 124 ] || { [ $rc -eq 137 ] && [ "${mortos:-0}" -eq 0 ]; }; then
  echo "*** TEMPO ESGOTADO ou processo morto de fora (limite ${LIMITE_S}s). NÃO é erro de prova. ***" >&2
  exit 124
fi
exit $rc'

ERRO="$(mktemp -t hardness-lean)"
trap 'rm -f "$ERRO"' EXIT
avisou=0
while :; do
  for v in $(seq 1 "$VAGAS"); do
    nome="hardness-lean-vaga-$v"
    # "create" separado de "start": o conflito de nome aparece aqui, sem se misturar à saída do Lean.
    if docker create --name "$nome" "${RESTRICOES[@]}" --network none \
        --memory "$MEMORIA" --memory-swap "$MEMORIA" --cpus 4 \
        -e LEAN_NUM_THREADS=2 -e LIMITE_S="$LIMITE_S" \
        "${VOLUMES[@]}" -v "$LEAN_DIR:/projeto:ro" -w /projeto \
        "$IMAGEM" bash -c "$DENTRO" lean "$@" >/dev/null 2>"$ERRO"; then
      trap 'docker rm -f "$nome" >/dev/null 2>&1; rm -f "$ERRO"; exit 130' INT TERM HUP
      docker start -a "$nome"; rc=$?
      if [ $rc -eq 137 ]; then
        echo "*** Saída 137: faltou memória no contêiner (limite $MEMORIA). NÃO é erro de prova. ***" >&2
      fi
      exit $rc
    fi
    if ! grep -qi 'already in use' "$ERRO"; then
      echo "*** O Docker recusou o contêiner. NÃO é erro de prova: ***" >&2
      cat "$ERRO" >&2
      exit 125
    fi
  done
  if [ $avisou -eq 0 ]; then echo "(esperando vaga: $VAGAS comandos Lean já rodando)" >&2; avisou=1; fi
  sleep "1.$((RANDOM % 10))"
done
