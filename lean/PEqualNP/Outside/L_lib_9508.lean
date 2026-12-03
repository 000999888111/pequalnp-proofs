import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_9508 :
    let edges : List (Nat × Nat) := [(0,5),(1,2),(2,11),(3,5),(4,11),(5,11),(6,11),(7,8),(7,11),(9,10),(9,11)]; let verts := List.range 12; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 11).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let extra := (8,9) :: edges; let ps := routes extra 1 9; routes edges 8 9 = [[8,7,11,9]] ∧ routes edges 1 9 = [[1,2,11,9]] ∧ ps.length = 2 ∧ ps.contains [1,2,11,9] = true ∧ ps.contains [1,2,11,7,8,9] = true := by
  decide +kernel
