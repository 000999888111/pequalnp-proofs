import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9514 :
    let edges : List (Nat × Nat) := [(0,7),(1,2),(1,7),(4,7),(5,6),(5,7)]; let verts := List.range 8; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 7).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let extra := (0,2) :: edges; let ps := routes extra 1 6; routes edges 0 2 = [[0,7,1,2]] ∧ routes edges 1 6 = [[1,7,5,6]] ∧ ps.length = 2 ∧ ps.contains [1,7,5,6] = true ∧ ps.contains [1,2,0,7,5,6] = true := by
  decide +kernel
