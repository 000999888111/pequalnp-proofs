import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_9499 :
    let edges : List (Nat × Nat) := [(0,3),(1,3),(2,3),(2,5),(2,9),(3,4),(3,8),(5,6),(5,10),(7,8)]; let verts := List.range 11; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 10).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let extra := (0,10) :: edges; let ps := routes extra 5 8; routes edges 0 10 = [[0,3,2,5,10]] ∧ routes edges 5 8 = [[5,2,3,8]] ∧ ps.length = 2 ∧ ps.contains [5,2,3,8] = true ∧ ps.contains [5,10,0,3,8] = true := by
  decide +kernel
