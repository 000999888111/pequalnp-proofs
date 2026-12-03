import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9435 :
    let edges : List (Nat × Nat) := [(0,2),(0,8),(1,5),(1,6),(3,4),(3,6),(6,8),(7,9),(8,9)]; let verts := List.range 10; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 9).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let extra := (0,5) :: edges; let ps := routes extra 4 9; routes edges 0 5 = [[0,8,6,1,5]] ∧ routes edges 4 9 = [[4,3,6,8,9]] ∧ ps.length = 2 ∧ ps.contains [4,3,6,8,9] = true ∧ ps.contains [4,3,6,1,5,0,8,9] = true := by
  decide +kernel
