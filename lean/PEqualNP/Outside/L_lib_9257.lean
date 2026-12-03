import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9257 :
    let edges : List (Nat × Nat) := [(0,1),(1,2),(1,6),(2,4),(3,4),(3,5),(3,7),(6,8)]; let verts := List.range 9; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 8).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let cut := edges.filter (fun e => e != (2,4)); routes edges 4 6 = [[4,2,1,6]] ∧ routes cut 4 6 = [] := by
  decide +kernel
