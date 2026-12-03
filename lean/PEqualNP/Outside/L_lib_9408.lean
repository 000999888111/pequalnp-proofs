import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9408 :
    let edges : List (Nat × Nat) := [(0,2),(0,4),(1,3),(3,4),(3,6),(4,5),(5,7)]; let verts := List.range 8; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 7).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let extra := (6,7) :: edges; let ps := routes extra 5 6; routes edges 6 7 = [[6,3,4,5,7]] ∧ routes edges 5 6 = [[5,4,3,6]] ∧ ps.length = 2 ∧ ps.contains [5,4,3,6] = true ∧ ps.contains [5,7,6] = true := by
  decide +kernel
