import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9209 :
    let edges : List (Nat × Nat) := [(0,1),(1,2),(1,4),(2,6),(2,9),(2,10),(2,11),(3,9),(5,8),(6,7)]; let verts := List.range 12; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 11).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let cut := edges.filter (fun e => e != (1,4)); routes edges 4 10 = [[4,1,2,10]] ∧ routes cut 4 10 = [] := by
  decide +kernel
