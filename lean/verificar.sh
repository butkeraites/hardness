#!/usr/bin/env bash
# Confere o projeto Lean, compilando do zero uma cópia numa pasta temporária do volume:
#  1. nada de sorry, admit, axiom, native_decide e afins no texto dos módulos pedidos nem no de
#     qualquer módulo do projeto que eles importem, direta ou indiretamente;
#  2. tudo compila, sem o aviso "declaration uses sorry" (pega também `example` anônimo);
#  3. toda constante do projeto usa só propext, Classical.choice e Quot.sound;
#  4. os módulos pedidos e todos os que já estão em commit podem ser importados juntos, sem nome
#     repetido. Os que não foram pedidos nem importados entram na versão do último commit.
# Sem argumentos, exige que estejam na pasta todos os módulos do Git (índice e último commit); se
# faltar algum, recusa antes de compilar.
# Uso: lean/verificar.sh                     confere tudo (Hardness/)
#      lean/verificar.sh Basic               confere Hardness/Basic.lean e o que ele importa
set -euo pipefail
DIR="$(cd "$(dirname "$0")" && pwd -P)"
cd "$DIR"

if [ $# -gt 0 ]; then
  arquivos=(); for m in "$@"; do
    m="${m%.lean}"; m="Hardness/${m#Hardness/}"
    [ -f "$m.lean" ] || { echo "REPROVADO: não existe $m.lean"; exit 1; }
    arquivos+=("$m.lean")
  done
else
  shopt -s nullglob; arquivos=(Hardness/*.lean)
  [ ${#arquivos[@]} -gt 0 ] || { echo "REPROVADO: nenhum módulo em Hardness/"; exit 1; }
  # O último commit entra na lista porque a etapa 4 traz de volta os módulos dele sem os exames 1 e 3.
  no_git="$(git ls-files -- Hardness; git ls-tree -r --name-only HEAD -- Hardness/)"
  no_git="$(printf '%s\n' "$no_git" | grep '\.lean$' | sort -u)" ||
    { echo "REPROVADO: o Git não lista nenhum módulo em Hardness/"; exit 1; }
  faltam="$(printf '%s\n' "$no_git" | grep -vxFf <(printf '%s\n' "${arquivos[@]}") || true)"
  [ -z "$faltam" ] || { echo "REPROVADO: módulos do Git que faltam na pasta:"; echo "$faltam"; exit 1; }
fi

# Versão do último commit, para a etapa 4; fica em rascunho/ (fora do git) porque o contêiner só vê lean/.
mkdir -p rascunho; C="$(mktemp -d "$DIR/rascunho/.commit.XXXXXX")"; trap 'rm -rf "$C"' EXIT
git -C "$DIR" archive HEAD . | tar -x -C "$C"
chmod -R a+rX "$C"

COMMIT="${C#"$DIR/"}"
"$DIR/no-conteiner.sh" env COMMIT="$COMMIT" bash docker/verificar-dentro.sh "${arquivos[@]}"
echo "APROVADO: ${arquivos[*]}"
