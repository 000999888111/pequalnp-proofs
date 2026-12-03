import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9280 :
    let edges : List (Nat × Nat) := [(1,4),(2,3),(3,5),(3,6),(4,7),(6,7),(7,8),(8,9)]; let verts := List.range 10; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 9).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let cut := edges.filter (fun e => e != (1,4)); routes edges 1 6 = [[1,4,7,6]] ∧ routes cut 1 6 = [] := by
  decide +kernel
