import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9511 :
    let edges : List (Nat × Nat) := [(0,4),(0,9),(1,3),(2,5),(3,5),(4,5),(4,6),(4,8),(5,7)]; let verts := List.range 10; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 9).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let extra := (1,2) :: edges; let ps := routes extra 3 6; routes edges 1 2 = [[1,3,5,2]] ∧ routes edges 3 6 = [[3,5,4,6]] ∧ ps.length = 2 ∧ ps.contains [3,5,4,6] = true ∧ ps.contains [3,1,2,5,4,6] = true := by
  decide +kernel
