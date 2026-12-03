import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9465 :
    let edges : List (Nat × Nat) := [(0,2),(0,9),(1,2),(1,6),(2,8),(3,9),(4,9),(5,9),(7,8)]; let verts := List.range 10; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 9).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let extra := (3,8) :: edges; let ps := routes extra 0 7; routes edges 3 8 = [[3,9,0,2,8]] ∧ routes edges 0 7 = [[0,2,8,7]] ∧ ps.length = 2 ∧ ps.contains [0,2,8,7] = true ∧ ps.contains [0,9,3,8,7] = true := by
  decide +kernel
