import Mathlib
import PEqualNP.Defs

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_9456 : (let edges : List (Nat × Nat) := [(0,3),(0,4),(1,4),(1,5),(1,8),(2,9),(2,11),(4,6),(7,10),(8,10),(8,11)]; let verts := List.range 12; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 11).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let extra := (6,9) :: edges; let ps := routes extra 1 9; routes edges 6 9 = [[6,4,1,8,11,2,9]] ∧ routes edges 1 9 = [[1,8,11,2,9]] ∧ ps.length = 2 ∧ ps.contains [1,8,11,2,9] = true ∧ ps.contains [1,4,6,9] = true) := by
  decide
