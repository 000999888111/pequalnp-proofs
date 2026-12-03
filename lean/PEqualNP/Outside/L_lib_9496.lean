import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9496 :
    let edges : List (Nat × Nat) := [(0,7),(1,3),(2,4),(3,8),(4,6),(5,8),(6,8),(8,9)]; let verts := List.range 10; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 9).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let extra := (4,9) :: edges; let ps := routes extra 1 6; routes edges 4 9 = [[4,6,8,9]] ∧ routes edges 1 6 = [[1,3,8,6]] ∧ ps.length = 2 ∧ ps.contains [1,3,8,6] = true ∧ ps.contains [1,3,8,9,4,6] = true := by
  decide +kernel
