import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9419 :
    let edges : List (Nat × Nat) := [(0,6),(1,9),(1,10),(2,3),(3,4),(3,5),(3,10),(4,8),(5,11),(6,10),(7,10)]; let verts := List.range 12; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 11).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let extra := (9,11) :: edges; let ps := routes extra 5 7; routes edges 9 11 = [[9,1,10,3,5,11]] ∧ routes edges 5 7 = [[5,3,10,7]] ∧ ps.length = 2 ∧ ps.contains [5,3,10,7] = true ∧ ps.contains [5,11,9,1,10,7] = true := by
  decide +kernel
