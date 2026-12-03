import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9335 :
    let edges : List (Nat × Nat) := [(0,1),(0,3),(2,4),(2,6),(3,9),(4,7),(4,8),(5,6),(6,9)]; let verts := List.range 10; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 9).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let cut := edges.filter (fun e => e != (0,1)); routes edges 1 2 = [[1,0,3,9,6,2]] ∧ routes cut 1 2 = [] := by
  decide +kernel
