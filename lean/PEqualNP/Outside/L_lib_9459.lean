import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9459 :
    let edges : List (Nat × Nat) := [(0,2),(0,3),(0,5),(1,2),(2,7),(4,7),(7,8)]; let verts := List.range 9; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 8).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let extra := (4,5) :: edges; let ps := routes extra 5 7; routes edges 4 5 = [[4,7,2,0,5]] ∧ routes edges 5 7 = [[5,0,2,7]] ∧ ps.length = 2 ∧ ps.contains [5,0,2,7] = true ∧ ps.contains [5,4,7] = true := by
  decide +kernel
