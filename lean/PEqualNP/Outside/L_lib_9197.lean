import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9197 :
    let edges : List (Nat × Nat) := [(0,1),(0,5),(0,10),(2,6),(3,9),(4,5),(4,8),(4,11),(5,7),(5,9),(6,7)]; let verts := List.range 12; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 11).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let cut := edges.filter (fun e => e != (4,5)); routes edges 10 11 = [[10,0,5,4,11]] ∧ routes cut 10 11 = [] := by
  decide +kernel
