import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9444 :
    let edges : List (Nat × Nat) := [(0,2),(1,4),(2,7),(3,5),(4,6),(5,6),(6,7)]; let verts := List.range 8; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 7).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let extra := (0,3) :: edges; let ps := routes extra 1 7; routes edges 0 3 = [[0,2,7,6,5,3]] ∧ routes edges 1 7 = [[1,4,6,7]] ∧ ps.length = 2 ∧ ps.contains [1,4,6,7] = true ∧ ps.contains [1,4,6,5,3,0,2,7] = true := by
  decide +kernel
