import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9411 :
    let edges : List (Nat × Nat) := [(0,1),(0,5),(1,2),(1,6),(2,7),(3,7),(4,5)]; let verts := List.range 8; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 7).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let extra := (0,7) :: edges; let ps := routes extra 1 4; routes edges 0 7 = [[0,1,2,7]] ∧ routes edges 1 4 = [[1,0,5,4]] ∧ ps.length = 2 ∧ ps.contains [1,0,5,4] = true ∧ ps.contains [1,2,7,0,5,4] = true := by
  decide +kernel
