import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9533 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,4),(0,7),(1,9),(1,10),(3,6),(4,6),(4,11),(5,11)]; let verts := List.range 12; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 11).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let extra := (1,3) :: edges; let ps := routes extra 2 3; routes edges 1 3 = [[1,0,4,6,3]] ∧ routes edges 2 3 = [[2,0,4,6,3]] ∧ ps.length = 2 ∧ ps.contains [2,0,4,6,3] = true ∧ ps.contains [2,0,1,3] = true := by
  decide +kernel
