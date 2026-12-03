import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9396 :
    let edges : List (Nat × Nat) := [(0,1),(1,4),(2,6),(3,5),(3,7),(4,5)]; let verts := List.range 8; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 7).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let extra := (1,7) :: edges; let ps := routes extra 0 5; routes edges 1 7 = [[1,4,5,3,7]] ∧ routes edges 0 5 = [[0,1,4,5]] ∧ ps.length = 2 ∧ ps.contains [0,1,4,5] = true ∧ ps.contains [0,1,7,3,5] = true := by
  decide +kernel
