import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9489 :
    let edges : List (Nat × Nat) := [(0,1),(0,5),(1,6),(1,7),(1,8),(2,4),(3,4),(4,6),(7,10),(8,9)]; let verts := List.range 11; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 10).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let extra := (2,10) :: edges; let ps := routes extra 3 8; routes edges 2 10 = [[2,4,6,1,7,10]] ∧ routes edges 3 8 = [[3,4,6,1,8]] ∧ ps.length = 2 ∧ ps.contains [3,4,6,1,8] = true ∧ ps.contains [3,4,2,10,7,1,8] = true := by
  decide +kernel
