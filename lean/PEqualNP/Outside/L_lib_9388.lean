import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9388 :
    let edges : List (Nat × Nat) := [(0,5),(0,6),(1,3),(1,5),(1,9),(1,11),(2,4),(2,5),(3,7),(5,8)]; let verts := List.range 12; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 11).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let extra := (7,11) :: edges; let ps := routes extra 3 8; routes edges 7 11 = [[7,3,1,11]] ∧ routes edges 3 8 = [[3,1,5,8]] ∧ ps.length = 2 ∧ ps.contains [3,1,5,8] = true ∧ ps.contains [3,7,11,1,5,8] = true := by
  decide +kernel
