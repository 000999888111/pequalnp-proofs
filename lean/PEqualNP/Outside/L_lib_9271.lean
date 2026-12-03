import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9271 :
    let edges : List (Nat × Nat) := [(0,3),(0,10),(1,6),(1,8),(1,9),(2,9),(2,11),(3,5),(3,7),(3,9),(4,6)]; let verts := List.range 12; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 11).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let cut := edges.filter (fun e => e != (1,6)); routes edges 5 6 = [[5,3,9,1,6]] ∧ routes cut 5 6 = [] := by
  decide +kernel
