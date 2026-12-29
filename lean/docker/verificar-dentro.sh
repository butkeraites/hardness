#!/usr/bin/env bash
# Parte de `lean/verificar.sh` que roda dentro do contêiner. Argumentos: arquivos .lean do projeto.
# Copia tudo primeiro, para que exame de texto e compilação vejam os mesmos arquivos.
set -euo pipefail
T=$(mktemp -d /projeto/.lake/verificar.XXXXXX); trap 'rm -rf "$T"' EXIT
mkdir "$T/.lake"; ln -s /projeto/.lake/packages "$T/.lake/packages"
cp -r Hardness "$T/"
cp lakefile.toml lake-manifest.json lean-toolchain docker/Axiomas.corpo.lean docker/Repetidos.corpo.lean "$T/"
cd "$T"

echo "== 1. texto proibido"
# Fecho dos imports: todo nome Hardness.X citado num arquivo e que exista como arquivo.
# Pega import em qualquer forma; citar o nome num comentário só faz examinar um arquivo a mais.
fila=("$@"); vistos=" "; exame=()
while [ ${#fila[@]} -gt 0 ]; do
  f="${fila[0]}"; fila=("${fila[@]:1}")
  case "$vistos" in *" $f "*) continue ;; esac
  vistos+="$f "; exame+=("$f")
  while read -r m; do
    g="${m//.//}.lean"; [ ! -f "$g" ] || fila+=("$g")
  done < <(grep -oE '\bHardness(\.[[:alnum:]_]+)+' "$f" || true)
done
echo "${#exame[@]} arquivo(s) examinado(s)"
if grep -HnEw 'sorry|admit|axiom|native_decide|sorryAx|ofReduceBool|implemented_by|unsafe|debug\.skipKernelTC' "${exame[@]}"; then
  echo "REPROVADO: texto proibido nas linhas acima."; exit 1
fi
printf '%s\n' "${exame[@]}" | sed 's/\.lean$//; s#/#.#g' > examinados.txt

echo "== 2. compilação do zero"
mods=(); for a in "$@"; do m="${a%.lean}"; mods+=("${m//\//.}"); done
ok=1; lake build "${mods[@]}" > build.log 2>&1 || ok=0
grep -v 'designed for use with the module system' build.log || true
[ $ok = 1 ] || { echo "REPROVADO: não compila."; exit 1; }
if grep -niE 'declaration uses.*sorry' build.log; then
  echo "REPROVADO: a compilação avisou que há prova incompleta."; exit 1
fi

echo "== 3. axiomas"
{ echo 'import Lean'; printf 'import %s\n' "${mods[@]}"; cat Axiomas.corpo.lean; } > Axiomas.lean
lake env lean Axiomas.lean

echo "== 4. importação conjunta com os módulos em commit"
# Arquivos fora do exame voltam à versão do commit; os que não estão em commit nem foram pedidos saem.
for f in Hardness/*.lean; do
  [ -f "$f" ] || continue
  grep -qxF "$f" <(printf '%s\n' "${exame[@]}") || rm "$f"
done
[ ! -d "/projeto/$COMMIT/Hardness" ] || cp -rn "/projeto/$COMMIT/Hardness/." Hardness/
# Aproveita o que o volume já compilou: o Lake compara o hash da fonte e refaz o que não bater.
[ ! -d /projeto/.lake/build ] || cp -rn /projeto/.lake/build/. .lake/build/ 2>/dev/null || true
todos=(); for f in Hardness/*.lean; do
  [ -f "$f" ] || continue; m="${f%.lean}"; todos+=("${m//\//.}"); done
if ! lake build "${todos[@]}" > junto.log 2>&1; then
  grep -E 'error|✖' junto.log | head -30 || true
  echo "REPROVADO: algum módulo em commit não compila junto com os pedidos (veja acima)."; exit 1
fi
printf 'import %s\n' "${todos[@]}" > Junto.lean
if ! lake env lean Junto.lean > junto.log 2>&1; then
  cat junto.log
  { echo 'import Lean'; cat Repetidos.corpo.lean; } > Repetidos.lean
  printf '%s\n' "${todos[@]}" > todos.txt
  lake env lean Repetidos.lean | while read -r nome onde; do
    echo "NOME REPETIDO: $nome, em $onde"
    for m in $onde; do grep -HnE "(def|theorem|lemma|structure|abbrev|instance|inductive|class) [^ ]*\b${nome##*.}\b" "${m//.//}.lean" || true; done
  done
  echo "REPROVADO: os módulos não podem ser importados juntos."; exit 1
fi
echo "${#todos[@]} módulos importados juntos, sem nome repetido"
