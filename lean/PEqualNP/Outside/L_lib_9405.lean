import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9405 :
    let edges : List (Nat × Nat) := [(0,10),(1,5),(1,6),(2,10),(3,9),(4,8),(6,8),(7,11),(8,9),(8,11)]; let verts := List.range 12; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 11).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let extra := (5,7) :: edges; let ps := routes extra 4 7; routes edges 5 7 = [[5,1,6,8,11,7]] ∧ routes edges 4 7 = [[4,8,11,7]] ∧ ps.length = 2 ∧ ps.contains [4,8,11,7] = true ∧ ps.contains [4,8,6,1,5,7] = true := by
  decide +kernel
