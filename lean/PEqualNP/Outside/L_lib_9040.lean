import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9040 :
    let edges : List (Nat × Nat) := [(0,1),(0,4),(1,2),(1,3),(2,4),(2,5),(3,4),(3,5)]; let ext := (0,5) :: edges; let verts := List.range 6; let col := fun (x i : Nat) => if i == 0 then 0 else if i == 1 then 1 else x / 3 ^ (i-2) % 3; let near := fun (x y : Nat) => (verts.filter (fun j => col x j != col y j)).length == 1; let summarize :=  fun (g : List (Nat × Nat)) => let valid := (List.range 81).filter (fun x => g.all (fun e => col x e.1 != col x e.2)); let step := fun (s : List Nat) => valid.filter (fun y => s.contains y || s.any (fun x => near x y)); let reach := (List.range 3).foldl (fun (s : List Nat) _ => step s) [38]; (valid.length, reach.length, step reach == reach, valid.contains 38); verts.map (col 38) = [0,1,2,0,1,1] ∧ summarize edges = (8,8,true,true) ∧ summarize ext = (7,7,true,true) := by
  decide +kernel
