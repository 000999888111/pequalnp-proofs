import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9384 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,4),(0,5),(0,9),(3,4),(5,6),(5,7),(5,8)]; let verts := List.range 10; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 9).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let extra := (1,7) :: edges; let ps := routes extra 2 8; routes edges 1 7 = [[1,0,5,7]] ∧ routes edges 2 8 = [[2,0,5,8]] ∧ ps.length = 2 ∧ ps.contains [2,0,5,8] = true ∧ ps.contains [2,0,1,7,5,8] = true := by
  decide +kernel
