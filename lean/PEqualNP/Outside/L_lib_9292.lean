import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9292 :
    let edges : List (Nat × Nat) := [(0,8),(1,7),(2,9),(3,4),(4,5),(4,6),(4,8),(6,9),(6,10)]; let verts := List.range 11; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 10).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let cut := edges.filter (fun e => e != (6,9)); routes edges 3 9 = [[3,4,6,9]] ∧ routes cut 3 9 = [] := by
  decide +kernel
