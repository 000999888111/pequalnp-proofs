import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9428 :
    let edges : List (Nat × Nat) := [(0,1),(1,2),(1,6),(1,9),(3,5),(4,7),(4,9),(5,9),(8,9)]; let verts := List.range 10; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 9).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let extra := (0,8) :: edges; let ps := routes extra 2 3; routes edges 0 8 = [[0,1,9,8]] ∧ routes edges 2 3 = [[2,1,9,5,3]] ∧ ps.length = 2 ∧ ps.contains [2,1,9,5,3] = true ∧ ps.contains [2,1,0,8,9,5,3] = true := by
  decide +kernel
