import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9422 :
    let edges : List (Nat × Nat) := [(0,4),(1,3),(2,5),(2,7),(3,6),(4,5)]; let verts := List.range 8; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 7).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let extra := (0,2) :: edges; let ps := routes extra 0 7; routes edges 0 2 = [[0,4,5,2]] ∧ routes edges 0 7 = [[0,4,5,2,7]] ∧ ps.length = 2 ∧ ps.contains [0,4,5,2,7] = true ∧ ps.contains [0,2,7] = true := by
  decide +kernel
