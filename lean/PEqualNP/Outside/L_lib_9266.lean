import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9266 :
    let edges : List (Nat × Nat) := [(0,4),(0,6),(1,6),(2,9),(3,5),(3,9),(6,8),(7,11),(8,9),(8,10)]; let verts := List.range 12; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 11).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let cut := edges.filter (fun e => e != (6,8)); routes edges 1 10 = [[1,6,8,10]] ∧ routes cut 1 10 = [] := by
  decide +kernel
