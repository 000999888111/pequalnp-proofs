import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9288 :
    let edges : List (Nat × Nat) := [(0,2),(0,7),(0,9),(1,8),(3,4),(3,6),(4,5),(4,8),(4,9)]; let verts := List.range 10; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 9).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let cut := edges.filter (fun e => e != (4,9)); routes edges 5 7 = [[5,4,9,0,7]] ∧ routes cut 5 7 = [] := by
  decide +kernel
