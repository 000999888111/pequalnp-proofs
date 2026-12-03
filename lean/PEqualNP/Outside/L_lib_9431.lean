import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem PEqualNP.Outside.L_lib_9431 : (let edges : List (Nat × Nat) := [(0,1),(0,2),(0,6),(0,9),(1,8),(3,6),(5,6),(5,7),(8,10)]; let verts := List.range 11; let routes := fun (g : List (Nat × Nat)) (src dst : Nat) => let grow := fun (walks : List (List Nat)) => walks.flatMap (fun walk => let h := walk.headD src; if h == dst then [walk] else (verts.filter (fun v => !(walk.contains v) && g.contains (min h v, max h v))).map (fun v => v :: walk)); let done_ := (List.range 10).foldl (fun walks _ => grow walks) [[src]]; (done_.filter (fun walk => walk.headD src == dst)).map List.reverse; let extra := (2,8) :: edges; let ps := routes extra 2 10; routes edges 2 8 = [[2,0,1,8]] ∧ routes edges 2 10 = [[2,0,1,8,10]] ∧ ps.length = 2 ∧ ps.contains [2,0,1,8,10] = true ∧ ps.contains [2,8,10] = true) := by
  first
  | decide +kernel
  | (dsimp only; decide +kernel)
  | decide
  | (dsimp only; decide)
  | rfl
