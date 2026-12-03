import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9462 :
    let edges : List (Nat × Nat) := [(0,9),(1,6),(2,4),(2,5),(2,9),(3,6),(3,7),(4,10),(5,6),(8,9)]; let verts := List.range 11; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 10).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let extra := (0,5) :: edges; let ps := routes extra 3 10; routes edges 0 5 = [[0,9,2,5]] ∧ routes edges 3 10 = [[3,6,5,2,4,10]] ∧ ps.length = 2 ∧ ps.contains [3,6,5,2,4,10] = true ∧ ps.contains [3,6,5,0,9,2,4,10] = true := by
  decide +kernel
