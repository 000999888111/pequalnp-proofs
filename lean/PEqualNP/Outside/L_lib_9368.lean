import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9368 : (let edges : List (Nat × Nat) := [(0,6),(1,3),(2,9),(3,6),(4,5),(4,9),(6,7),(6,8),(6,9),(7,10)]; let verts := List.range 11; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 10).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let cut := edges.filter (fun e => e != (7,10)); routes edges 8 10 = [[8,6,7,10]] ∧ routes cut 8 10 = []) := by
  decide
