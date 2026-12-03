import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9222 :
    let edges : List (Nat × Nat) := [(0,10),(1,10),(2,6),(3,8),(4,8),(5,6),(6,7),(6,11),(8,9),(8,11),(10,11)]; let verts := List.range 12; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 11).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let cut := edges.filter (fun e => e != (2,6)); routes edges 2 3 = [[2,6,11,8,3]] ∧ routes cut 2 3 = [] := by
  decide +kernel
