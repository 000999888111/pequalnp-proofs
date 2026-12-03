import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9331 :
    let edges : List (Nat × Nat) := [(0,6),(1,5),(2,3),(3,4),(3,6),(5,6),(5,7)]; let verts := List.range 8; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 7).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let cut := edges.filter (fun e => e != (3,6)); routes edges 0 4 = [[0,6,3,4]] ∧ routes cut 0 4 = [] := by
  decide +kernel
