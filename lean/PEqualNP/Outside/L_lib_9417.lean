import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9417 :
    let edges : List (Nat × Nat) := [(0,1),(1,3),(2,3),(2,4),(2,5),(2,6),(2,7)]; let verts := List.range 8; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 7).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let extra := (0,4) :: edges; let ps := routes extra 1 7; routes edges 0 4 = [[0,1,3,2,4]] ∧ routes edges 1 7 = [[1,3,2,7]] ∧ ps.length = 2 ∧ ps.contains [1,3,2,7] = true ∧ ps.contains [1,0,4,2,7] = true := by
  decide +kernel
