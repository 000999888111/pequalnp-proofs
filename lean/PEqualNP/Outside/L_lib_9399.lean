import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9399 :
    let edges : List (Nat × Nat) := [(0,5),(1,3),(2,3),(2,5),(2,9),(3,4),(5,7),(6,9),(7,8)]; let verts := List.range 10; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 9).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let extra := (0,8) :: edges; let ps := routes extra 0 3; routes edges 0 8 = [[0,5,7,8]] ∧ routes edges 0 3 = [[0,5,2,3]] ∧ ps.length = 2 ∧ ps.contains [0,5,2,3] = true ∧ ps.contains [0,8,7,5,2,3] = true := by
  decide +kernel
