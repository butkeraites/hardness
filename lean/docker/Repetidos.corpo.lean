/-! Lista os nomes definidos por mais de um módulo de `todos.txt`, um por linha, com os módulos.
Lê cada `.olean` em separado, porque a importação conjunta para no primeiro nome repetido. -/
open Lean

run_cmd do
  let mut donos : Std.HashMap Name (List Name) := {}
  for linha in ← IO.FS.lines "todos.txt" do
    let m := linha.toName
    let (dados, _) ← readModuleData (← findOLean m)
    for c in dados.constNames do
      -- `congr_simp`, `eq_1` etc. são gerados pelo Lean em cada módulo e não atrapalham o import
      let fim := (match c with | .str _ s => s | _ => "")
      let gerado := ["congr_simp", "eq_def"].contains fim || fim.startsWith "eq_"
      unless c.isInternalDetail || isPrivateName c || gerado do
        donos := donos.insert c (m :: donos.getD c [])
  for (c, ms) in donos do
    -- campos, `mk`, `rec` etc. seguem o nome principal: basta mostrar este
    if ms.length > 1 && (donos.getD c.getPrefix []).length ≤ 1 then
      IO.println s!"{c} {" ".intercalate (ms.map toString)}"
