import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9318 :
    let edges : List (Nat × Nat) := [(0,4),(0,5),(0,6),(1,9),(2,4),(3,4),(4,9),(6,7),(6,8),(6,10)]; let verts := List.range 11; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 10).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let cut := edges.filter (fun e => e != (1,9)); routes edges 0 1 = [[0,4,9,1]] ∧ routes cut 0 1 = [] := by
  decide +kernel
