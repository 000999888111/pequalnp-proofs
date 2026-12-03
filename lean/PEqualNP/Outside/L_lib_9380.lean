import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9380 :
    let edges : List (Nat × Nat) := [(0,2),(1,9),(2,6),(2,9),(3,9),(4,9),(5,9),(6,7),(6,8)]; let verts := List.range 10; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 9).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let cut := edges.filter (fun e => e != (2,9)); routes edges 3 7 = [[3,9,2,6,7]] ∧ routes cut 3 7 = [] := by
  decide +kernel
