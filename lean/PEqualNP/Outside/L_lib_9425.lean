import PEqualNP.Defs

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_9425 : (let edges : List (Nat × Nat) := [(0,5),(0,9),(1,4),(1,5),(1,10),(2,6),(2,8),(3,4),(5,6),(7,9)]; let verts := List.range 11; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 10).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let extra := (2,10) :: edges; let ps := routes extra 8 9; routes edges 2 10 = [[2,6,5,1,10]] ∧ routes edges 8 9 = [[8,2,6,5,0,9]] ∧ ps.length = 2 ∧ ps.contains [8,2,6,5,0,9] = true ∧ ps.contains [8,2,10,1,5,0,9] = true) := by
  decide +kernel
