import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_20274_aux

set_option maxRecDepth 100000 in
theorem main :
    let blocks : List (List (Nat × Nat)) := [[(2,2),(3,2),(4,2),(6,2),(7,1),(8,2)]]; let colors := List.range 3; let pathCount := fun (e : Nat × Nat) (d : Nat) => ((List.range (2 ^ (e.1-1))).filter fun w => (e.2 + ((List.range (e.1-1)).map (fun i => if w.testBit i then 2 else 1)).sum) % 3 == d).length; let tab := blocks.map (fun b => colors.map (fun d => (b.map (fun e => pathCount e d)).prod)); tab.getD 0 [] = [29799,31218,0] := by
  first
    | decide +kernel
    | decide
    | rfl

end PEqualNP.Outside.L_lib_20274_aux

theorem PEqualNP.Outside.L_lib_20274 :
    let blocks : List (List (Nat × Nat)) := [[(2,2),(3,2),(4,2),(6,2),(7,1),(8,2)]]; let colors := List.range 3; let pathCount := fun (e : Nat × Nat) (d : Nat) => ((List.range (2 ^ (e.1-1))).filter fun w => (e.2 + ((List.range (e.1-1)).map (fun i => if w.testBit i then 2 else 1)).sum) % 3 == d).length; let tab := blocks.map (fun b => colors.map (fun d => (b.map (fun e => pathCount e d)).prod)); tab.getD 0 [] = [29799,31218,0] :=
  PEqualNP.Outside.L_lib_20274_aux.main
