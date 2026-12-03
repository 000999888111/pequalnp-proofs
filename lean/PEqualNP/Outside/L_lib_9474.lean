import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9474 :
    let edges : List (Nat × Nat) := [(0,7),(1,8),(2,4),(2,7),(2,9),(3,7),(5,9),(6,10),(7,8),(9,10),(9,11)]; let verts := List.range 12; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 11).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let extra := (5,6) :: edges; let ps := routes extra 4 10; routes edges 5 6 = [[5,9,10,6]] ∧ routes edges 4 10 = [[4,2,9,10]] ∧ ps.length = 2 ∧ ps.contains [4,2,9,10] = true ∧ ps.contains [4,2,9,5,6,10] = true := by
  decide +kernel
