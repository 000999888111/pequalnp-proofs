import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9248 :
    let edges : List (Nat × Nat) := [(0,2),(0,7),(1,7),(3,8),(4,8),(5,8),(6,7),(6,8),(7,9)]; let verts := List.range 10; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 9).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let cut := edges.filter (fun e => e != (6,8)); routes edges 0 4 = [[0,7,6,8,4]] ∧ routes cut 0 4 = [] := by
  decide +kernel
