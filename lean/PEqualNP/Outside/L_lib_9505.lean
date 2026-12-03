import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9505 :
    let edges : List (Nat × Nat) := [(0,1),(1,2),(1,4),(2,5),(4,6),(5,7)]; let verts := List.range 8; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 7).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let extra := (2,6) :: edges; let ps := routes extra 0 7; routes edges 2 6 = [[2,1,4,6]] ∧ routes edges 0 7 = [[0,1,2,5,7]] ∧ ps.length = 2 ∧ ps.contains [0,1,2,5,7] = true ∧ ps.contains [0,1,4,6,2,5,7] = true := by
  decide +kernel
