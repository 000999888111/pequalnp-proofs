import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9191 :
    let edges : List (Nat × Nat) := [(0,2),(0,8),(1,3),(3,6),(3,8),(4,7),(4,8),(4,9),(5,6),(6,11)]; let verts := List.range 12; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 11).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let cut := edges.filter (fun e => e != (3,6)); routes edges 0 11 = [[0,8,3,6,11]] ∧ routes cut 0 11 = [] := by
  decide +kernel
