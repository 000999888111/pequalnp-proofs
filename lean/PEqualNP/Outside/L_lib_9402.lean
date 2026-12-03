import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9402 :
    let edges : List (Nat × Nat) := [(0,8),(0,10),(1,8),(2,3),(2,7),(3,6),(3,8),(4,7),(5,8),(6,9)]; let verts := List.range 11; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 10).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let extra := (3,10) :: edges; let ps := routes extra 4 8; routes edges 3 10 = [[3,8,0,10]] ∧ routes edges 4 8 = [[4,7,2,3,8]] ∧ ps.length = 2 ∧ ps.contains [4,7,2,3,8] = true ∧ ps.contains [4,7,2,3,10,0,8] = true := by
  decide +kernel
