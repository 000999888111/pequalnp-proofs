import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9523 :
    let edges : List (Nat × Nat) := [(0,6),(0,9),(1,9),(2,4),(3,4),(3,5),(3,6),(3,8),(3,11),(9,10)]; let verts := List.range 12; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 11).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let extra := (2,9) :: edges; let ps := routes extra 0 5; routes edges 2 9 = [[2,4,3,6,0,9]] ∧ routes edges 0 5 = [[0,6,3,5]] ∧ ps.length = 2 ∧ ps.contains [0,6,3,5] = true ∧ ps.contains [0,9,2,4,3,5] = true := by
  decide +kernel
