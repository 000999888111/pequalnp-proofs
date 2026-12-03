import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9252 :
    let edges : List (Nat × Nat) := [(0,2),(1,6),(2,7),(3,11),(4,5),(4,7),(6,11),(7,11),(8,11),(9,10)]; let verts := List.range 12; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 11).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let cut := edges.filter (fun e => e != (2,7)); routes edges 0 5 = [[0,2,7,4,5]] ∧ routes cut 0 5 = [] := by
  decide +kernel
