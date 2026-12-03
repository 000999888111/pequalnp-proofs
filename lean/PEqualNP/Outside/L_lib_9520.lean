import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9520 :
    let edges : List (Nat × Nat) := [(0,3),(0,10),(1,5),(1,7),(2,5),(3,4),(3,7),(3,8),(3,9),(6,10)]; let verts := List.range 11; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 10).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let extra := (1,6) :: edges; let ps := routes extra 2 4; routes edges 1 6 = [[1,7,3,0,10,6]] ∧ routes edges 2 4 = [[2,5,1,7,3,4]] ∧ ps.length = 2 ∧ ps.contains [2,5,1,7,3,4] = true ∧ ps.contains [2,5,1,6,10,0,3,4] = true := by
  decide +kernel
