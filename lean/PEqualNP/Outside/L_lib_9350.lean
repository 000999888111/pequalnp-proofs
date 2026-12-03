import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9350 :
    let edges : List (Nat × Nat) := [(0,3),(0,6),(1,10),(2,4),(2,10),(5,10),(6,8),(7,9),(8,9)]; let verts := List.range 11; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 10).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let cut := edges.filter (fun e => e != (2,4)); routes edges 4 5 = [[4,2,10,5]] ∧ routes cut 4 5 = [] := by
  decide +kernel
