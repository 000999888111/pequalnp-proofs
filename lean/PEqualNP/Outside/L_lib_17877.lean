import Mathlib.Algebra.BigOperators.Group.List.Basic

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_lib_17877 :
    (let blocks : List (List (Nat × Nat)) := [[(2,2),(3,2),(5,1),(6,2),(6,1)]]; let colors := List.range 3; let pathCount := fun (e : Nat × Nat) (d : Nat) => ((List.range (2 ^ (e.1-1))).filter fun w => (e.2 + ((List.range (e.1-1)).map (fun i => if w.testBit i then 2 else 1)).sum) % 3 == d).length; let tab := blocks.map (fun b => colors.map (fun d => (b.map (fun e => pathCount e d)).prod)); tab.getD 0 [] = [605,660,0]) := by
  decide +kernel
