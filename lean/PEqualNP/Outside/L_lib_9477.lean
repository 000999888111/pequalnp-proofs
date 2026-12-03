import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9477 :
    let edges : List (Nat × Nat) := [(0,2),(0,3),(0,4),(0,6),(0,7),(1,9),(4,8),(5,6)]; let verts := List.range 10; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 9).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let extra := (5,8) :: edges; let ps := routes extra 6 8; routes edges 5 8 = [[5,6,0,4,8]] ∧ routes edges 6 8 = [[6,0,4,8]] ∧ ps.length = 2 ∧ ps.contains [6,0,4,8] = true ∧ ps.contains [6,5,8] = true := by
  decide +kernel
