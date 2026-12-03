import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9480 :
    let edges : List (Nat × Nat) := [(0,1),(0,7),(1,2),(2,3),(2,4),(2,5),(2,8),(4,6)]; let verts := List.range 9; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 8).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let extra := (3,7) :: edges; let ps := routes extra 0 3; routes edges 3 7 = [[3,2,1,0,7]] ∧ routes edges 0 3 = [[0,1,2,3]] ∧ ps.length = 2 ∧ ps.contains [0,1,2,3] = true ∧ ps.contains [0,7,3] = true := by
  decide +kernel
