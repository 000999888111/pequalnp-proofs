import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9441 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,9),(2,6),(2,7),(3,5),(4,9),(8,9)]; let verts := List.range 10; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 9).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let extra := (7,8) :: edges; let ps := routes extra 4 6; routes edges 7 8 = [[7,2,0,9,8]] ∧ routes edges 4 6 = [[4,9,0,2,6]] ∧ ps.length = 2 ∧ ps.contains [4,9,0,2,6] = true ∧ ps.contains [4,9,8,7,2,6] = true := by
  decide +kernel
