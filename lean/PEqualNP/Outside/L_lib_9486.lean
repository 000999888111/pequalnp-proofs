import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_9486 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(3,6),(3,8),(3,9),(4,7),(5,8),(9,10)]; let verts := List.range 11; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 10).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let extra := (5,10) :: edges; let ps := routes extra 0 10; routes edges 5 10 = [[5,8,3,9,10]] ∧ routes edges 0 10 = [[0,3,9,10]] ∧ ps.length = 2 ∧ ps.contains [0,3,9,10] = true ∧ ps.contains [0,3,8,5,10] = true := by
  decide +kernel
