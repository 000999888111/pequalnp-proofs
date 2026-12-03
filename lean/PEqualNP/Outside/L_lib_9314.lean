import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9314 :
    let edges : List (Nat × Nat) := [(0,1),(0,8),(1,2),(1,5),(1,6),(3,8),(6,7)]; let verts := List.range 9; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 8).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let cut := edges.filter (fun e => e != (1,6)); routes edges 2 7 = [[2,1,6,7]] ∧ routes cut 2 7 = [] := by
  decide +kernel
