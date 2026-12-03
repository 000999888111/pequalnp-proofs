import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9517 :
    let edges : List (Nat × Nat) := [(0,5),(1,6),(1,7),(1,8),(2,4),(2,7),(3,8),(5,7),(6,9),(8,10)]; let verts := List.range 11; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 10).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let extra := (7,9) :: edges; let ps := routes extra 0 1; routes edges 7 9 = [[7,1,6,9]] ∧ routes edges 0 1 = [[0,5,7,1]] ∧ ps.length = 2 ∧ ps.contains [0,5,7,1] = true ∧ ps.contains [0,5,7,9,6,1] = true := by
  decide +kernel
