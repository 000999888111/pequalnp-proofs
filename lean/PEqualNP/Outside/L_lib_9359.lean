import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9359 :
    let edges : List (Nat × Nat) := [(0,4),(1,3),(2,10),(3,5),(3,9),(4,9),(5,8),(5,10),(6,10),(7,8)]; let verts := List.range 11; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 10).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let cut := edges.filter (fun e => e != (5,10)); routes edges 9 10 = [[9,3,5,10]] ∧ routes cut 9 10 = [] := by
  decide +kernel
