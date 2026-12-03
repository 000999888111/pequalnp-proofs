import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9276 :
    let edges : List (Nat × Nat) := [(0,5),(1,5),(1,6),(2,5),(2,7),(3,5),(4,5)]; let verts := List.range 8; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 7).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let cut := edges.filter (fun e => e != (1,5)); routes edges 1 7 = [[1,5,2,7]] ∧ routes cut 1 7 = [] := by
  decide +kernel
