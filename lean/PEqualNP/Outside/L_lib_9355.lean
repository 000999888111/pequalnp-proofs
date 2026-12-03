import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_9355 :
    let edges : List (Nat × Nat) := [(0,3),(1,9),(2,10),(3,8),(4,6),(5,7),(6,7),(6,9),(8,9),(9,10)]; let verts := List.range 11; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 10).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let cut := edges.filter (fun e => e != (5,7)); routes edges 1 5 = [[1,9,6,7,5]] ∧ routes cut 1 5 = [] := by
  decide +kernel
