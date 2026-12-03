import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9299 :
    let edges : List (Nat × Nat) := [(0,4),(0,10),(1,5),(1,7),(2,11),(3,6),(3,10),(5,10),(7,11),(8,10),(9,11)]; let verts := List.range 12; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 11).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let cut := edges.filter (fun e => e != (0,4)); routes edges 2 4 = [[2,11,7,1,5,10,0,4]] ∧ routes cut 2 4 = [] := by
  decide +kernel
