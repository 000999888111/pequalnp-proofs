import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9529 :
    let edges : List (Nat × Nat) := [(0,3),(0,4),(0,5),(0,7),(1,4),(2,5),(3,8),(4,6)]; let verts := List.range 9; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 8).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let extra := (1,8) :: edges; let ps := routes extra 1 5; routes edges 1 8 = [[1,4,0,3,8]] ∧ routes edges 1 5 = [[1,4,0,5]] ∧ ps.length = 2 ∧ ps.contains [1,4,0,5] = true ∧ ps.contains [1,8,3,0,5] = true := by
  decide +kernel
