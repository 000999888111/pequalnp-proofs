import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9295 :
    let edges : List (Nat × Nat) := [(0,6),(1,7),(2,6),(2,7),(3,6),(4,7),(5,6)]; let verts := List.range 8; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 7).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let cut := edges.filter (fun e => e != (2,7)); routes edges 4 6 = [[4,7,2,6]] ∧ routes cut 4 6 = [] := by
  decide +kernel
