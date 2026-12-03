import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_9492 :
    let edges : List (Nat × Nat) := [(0,2),(0,3),(0,4),(0,5),(0,6),(0,8),(1,3),(6,9),(7,9)]; let verts := List.range 10; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 9).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let extra := (1,8) :: edges; let ps := routes extra 7 8; routes edges 1 8 = [[1,3,0,8]] ∧ routes edges 7 8 = [[7,9,6,0,8]] ∧ ps.length = 2 ∧ ps.contains [7,9,6,0,8] = true ∧ ps.contains [7,9,6,0,3,1,8] = true := by
  decide +kernel
