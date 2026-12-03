import Mathlib
import PEqualNP.Defs

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_9468 : (let edges : List (Nat × Nat) := [(0,7),(0,11),(1,9),(2,5),(3,6),(4,10),(5,6),(6,7),(9,10),(9,11)]; let verts := List.range 12; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 11).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let extra := (3,10) :: edges; let ps := routes extra 0 10; routes edges 3 10 = [[3,6,7,0,11,9,10]] ∧ routes edges 0 10 = [[0,11,9,10]] ∧ ps.length = 2 ∧ ps.contains [0,11,9,10] = true ∧ ps.contains [0,7,6,3,10] = true) := by
  decide
