import OuterPolygon
import Lean.Replay
import Lean.Util.CollectAxioms

open Lean

#check OuterPolygon.quadrilateral
#check OuterPolygon.explicit_quadrilateral
#check OuterPolygon.circumscribed_polygon
#check OuterPolygon.strict_coefficient

run_cmd
  for target in [``OuterPolygon.quadrilateral, ``OuterPolygon.explicit_quadrilateral,
      ``OuterPolygon.circumscribed_polygon, ``OuterPolygon.strict_coefficient,
      ``OuterPolygon.polygon_estimate_of_contacts] do
    let assumptions ← collectAxioms target
    unless assumptions.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "Unexpected axioms in {target}: {assumptions}"
    logInfo m!"{target}: {assumptions}"

/-- Recheck the compiled project declarations in a fresh kernel environment
containing only their upstream dependencies. Run with lake env lean --run Audit.lean. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let project := `OuterPolygon
  let loaded ← importModules #[{module := project}] {}
  let mut imports : Array Import := #[]
  let mut declarations : Std.HashMap Name ConstantInfo := {}
  let mut moduleCount := 0
  for (name, data) in loaded.header.moduleNames.zip loaded.header.moduleData do
    if project.isPrefixOf name then
      moduleCount := moduleCount + 1
      for imp in data.imports do
        if !project.isPrefixOf imp.module && !imports.any (fun x => x.module == imp.module) then
          imports := imports.push imp
      for ci in data.constants do
        if ci.isAxiom then throw <| IO.userError s!"Project declared an axiom: {ci.name}"
        declarations := declarations.insert ci.name ci
  let base ← importModules imports {}
  if base.contains `OuterPolygon.quadrilateral then
    throw <| IO.userError "Replay base already contains the target"
  let checked ← base.replay declarations
  for target in [`OuterPolygon.explicit_quadrilateral, `OuterPolygon.circumscribed_polygon,
      `OuterPolygon.strict_coefficient] do
    unless checked.contains target do
      throw <| IO.userError s!"Target missing after replay: {target}"
  IO.println s!"Kernel replay passed for {moduleCount} project modules ({declarations.size} declarations)."
