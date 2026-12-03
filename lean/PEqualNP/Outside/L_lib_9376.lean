import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9376 :
    let edges : List (Nat × Nat) := [(1,5),(1,9),(2,4),(2,7),(2,8),(2,9),(3,7),(6,7)]; let verts := List.range 10; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 9).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let cut := edges.filter (fun e => e != (2,9)); routes edges 5 8 = [[5,1,9,2,8]] ∧ routes cut 5 8 = [] := by
  decide +kernel
