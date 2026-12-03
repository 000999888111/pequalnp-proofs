import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9310 :
    let edges : List (Nat × Nat) := [(0,2),(0,3),(1,4),(2,5),(2,8),(3,4),(3,6),(4,7)]; let verts := List.range 9; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 8).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let cut := edges.filter (fun e => e != (3,4)); routes edges 0 1 = [[0,3,4,1]] ∧ routes cut 0 1 = [] := by
  decide +kernel
