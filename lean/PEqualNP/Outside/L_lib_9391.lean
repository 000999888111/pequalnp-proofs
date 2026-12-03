import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9391 :
    let edges : List (Nat × Nat) := [(0,1),(1,3),(1,8),(2,7),(3,4),(3,5),(5,11),(6,11),(7,11),(9,11),(10,11)]; let verts := List.range 12; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 11).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let extra := (0,5) :: edges; let ps := routes extra 4 10; routes edges 0 5 = [[0,1,3,5]] ∧ routes edges 4 10 = [[4,3,5,11,10]] ∧ ps.length = 2 ∧ ps.contains [4,3,5,11,10] = true ∧ ps.contains [4,3,1,0,5,11,10] = true := by
  decide +kernel
