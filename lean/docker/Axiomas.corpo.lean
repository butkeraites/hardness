/-! Corpo do conferidor de axiomas. `lean/verificar.sh` põe antes dele `import Lean` e os módulos.
Lista os axiomas de cada teorema do projeto; reprova se houver algum além de `propext`,
`Classical.choice` e `Quot.sound`, se algum módulo do projeto declarar axioma, ou se algum módulo
importado não estiver em `examinados.txt` (os que passaram pelo exame de texto). -/
open Lean Elab Command

run_cmd do
  let permitidos : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let examinados := (← IO.FS.lines "examinados.txt").map String.toName
  let mut ruins := 0
  let mut total := 0
  for (nome, idx) in env.header.moduleNames.zipIdx do
    unless nome.getRoot == `Hardness do continue
    unless examinados.contains nome do throwError "REPROVADO: {nome} não passou pelo exame de texto"
    IO.println s!"-- {nome}"
    for c in env.header.moduleData[idx]!.constNames do
      let some info := env.find? c | continue
      let axs ← liftCoreM (collectAxioms c)
      let fora := axs.filter (!permitidos.contains ·)
      if info.isAxiom || !fora.isEmpty then
        ruins := ruins + 1
        IO.println s!"REPROVADO {c}: {fora}"
      else if (info matches .thmInfo _) && !c.isInternalDetail && !isPrivateName c then
        total := total + 1
        IO.println s!"{c}: {axs.toList}"
  IO.println s!"{total} teoremas listados, {ruins} declarações com axioma proibido"
  if ruins > 0 then throwError "REPROVADO: axioma proibido"
