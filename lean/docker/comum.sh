# Restrições comuns a todo contêiner deste projeto.
# Monta só a pasta lean/; elan, .lake e o cache ficam em volumes nomeados próprios.
LEAN_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)"
IMAGEM="hardness-lean:1"
VOLUMES=(
  -v hardness-lean-elan:/home/lean/.elan
  -v hardness-lean-lake:/projeto/.lake
  -v hardness-lean-cache:/home/lean/.cache
)
RESTRICOES=(
  --platform linux/arm64 --rm --init
  --user 10001:10001
  --cap-drop ALL
  --security-opt no-new-privileges
  --read-only --tmpfs /tmp:rw,size=512m,mode=1777
  --pids-limit 512
)
# Ponto de montagem vazio: a pasta entra só para leitura, então o Docker não pode criá-lo.
mkdir -p "$LEAN_DIR/.lake"
