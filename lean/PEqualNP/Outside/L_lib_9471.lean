import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_9471 :
    let edges : List (Nat × Nat) := [(0,10),(1,7),(1,8),(1,9),(1,10),(2,4),(2,6),(2,8),(3,6),(5,10)]; let verts := List.range 11; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 10).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let extra := (3,7) :: edges; let ps := routes extra 1 4; routes edges 3 7 = [[3,6,2,8,1,7]] ∧ routes edges 1 4 = [[1,8,2,4]] ∧ ps.length = 2 ∧ ps.contains [1,8,2,4] = true ∧ ps.contains [1,7,3,6,2,4] = true := by
  decide +kernel
