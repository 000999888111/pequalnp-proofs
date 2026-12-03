import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9284 :
    let edges : List (Nat × Nat) := [(0,3),(0,5),(0,7),(1,4),(2,3),(3,8),(4,5),(6,9),(8,9)]; let verts := List.range 10; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 9).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let cut := edges.filter (fun e => e != (3,8)); routes edges 1 9 = [[1,4,5,0,3,8,9]] ∧ routes cut 1 9 = [] := by
  decide +kernel
