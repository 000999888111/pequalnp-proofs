import PEqualNP.Defs

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_9453 : let edges : List (Nat × Nat) := [(0,5),(1,8),(2,3),(2,5),(2,9),(3,4),(5,6),(5,8),(7,9)]; let verts := List.range 10; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 9).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let extra := (1,3) :: edges; let ps := routes extra 0 4; routes edges 1 3 = [[1,8,5,2,3]] ∧ routes edges 0 4 = [[0,5,2,3,4]] ∧ ps.length = 2 ∧ ps.contains [0,5,2,3,4] = true ∧ ps.contains [0,5,8,1,3,4] = true := by
  set_option synthInstance.maxSize 16384 in
    decide +kernel
