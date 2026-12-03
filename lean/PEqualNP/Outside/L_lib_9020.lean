import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9020 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,4),(1,4),(1,5),(2,4),(2,6),(3,5),(4,5)]; let ext := (5,6) :: edges; let verts := List.range 7; let col := fun (x i : Nat) => if i == 0 then 0 else if i == 1 then 1 else x / 3 ^ (i-2) % 3; let near := fun (x y : Nat) => (verts.filter (fun j => col x j != col y j)).length == 1; let summarize := fun (g : List (Nat × Nat)) => let valid := (List.range 243).filter (fun x => g.all (fun e => col x e.1 != col x e.2)); let step := fun (s : List Nat) => valid.filter (fun y => s.contains y || s.any (fun x => near x y)); let reach := (List.range 2).foldl (fun (s : List Nat) _ => step s) [187]; (valid.length, reach.length, step reach == reach, valid.contains 187); verts.map (col 187) = [0,1,1,2,2,0,2] ∧ summarize edges = (4,4,true,true) ∧ summarize ext = (2,2,true,true) := by
  decide +kernel
