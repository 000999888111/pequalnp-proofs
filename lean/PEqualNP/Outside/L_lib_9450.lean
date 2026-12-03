import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9450 :
    let edges : List (Nat × Nat) := [(0,6),(1,7),(2,3),(2,4),(4,6),(4,8),(5,9),(6,10),(6,11),(7,9)]; let verts := List.range 12; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 11).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let extra := (3,10) :: edges; let ps := routes extra 2 10; routes edges 3 10 = [[3,2,4,6,10]] ∧ routes edges 2 10 = [[2,4,6,10]] ∧ ps.length = 2 ∧ ps.contains [2,4,6,10] = true ∧ ps.contains [2,3,10] = true := by
  decide +kernel
