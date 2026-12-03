import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9447 :
    let edges : List (Nat × Nat) := [(0,8),(1,8),(2,4),(2,6),(3,6),(3,8),(5,8),(7,8),(8,9)]; let verts := List.range 10; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 9).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let extra := (4,9) :: edges; let ps := routes extra 2 9; routes edges 4 9 = [[4,2,6,3,8,9]] ∧ routes edges 2 9 = [[2,6,3,8,9]] ∧ ps.length = 2 ∧ ps.contains [2,6,3,8,9] = true ∧ ps.contains [2,4,9] = true := by
  decide +kernel
