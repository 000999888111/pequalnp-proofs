import Mathlib
import PEqualNP.Defs

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_9438 : (let edges : List (Nat × Nat) := [(0,3),(1,5),(2,5),(3,6),(4,11),(5,6),(6,8),(6,10),(6,11),(7,8),(9,10)]; let verts := List.range 12; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 11).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let extra := (5,7) :: edges; let ps := routes extra 8 9; routes edges 5 7 = [[5,6,8,7]] ∧ routes edges 8 9 = [[8,6,10,9]] ∧ ps.length = 2 ∧ ps.contains [8,6,10,9] = true ∧ ps.contains [8,7,5,6,10,9] = true) := by
  decide
