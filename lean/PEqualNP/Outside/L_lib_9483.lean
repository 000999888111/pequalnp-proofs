import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_9483 :
    let edges : List (Nat × Nat) := [(0,2),(1,2),(1,3),(1,9),(2,8),(4,5),(5,6),(6,9),(7,8)]; let verts := List.range 10; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 9).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let extra := (0,5) :: edges; let ps := routes extra 3 7; routes edges 0 5 = [[0,2,1,9,6,5]] ∧ routes edges 3 7 = [[3,1,2,8,7]] ∧ ps.length = 2 ∧ ps.contains [3,1,2,8,7] = true ∧ ps.contains [3,1,9,6,5,0,2,8,7] = true := by
  decide +kernel
