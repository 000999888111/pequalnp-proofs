import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9006 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,3),(3,6)]; let ext := (2,3) :: edges; let verts := List.range 7; let col := fun (x i : Nat) => if i == 0 then 0 else if i == 1 then 1 else x / 3 ^ (i-2) % 3; let near := fun (x y : Nat) => (verts.filter (fun j => col x j != col y j)).length == 1; let summarize :=  fun (g : List (Nat × Nat)) => let valid := (List.range 243).filter (fun x => g.all (fun e => col x e.1 != col x e.2)); let step := fun (s : List Nat) => valid.filter (fun y => s.contains y || s.any (fun x => near x y)); let reach := (List.range 3).foldl (fun (s : List Nat) _ => step s) [133]; (valid.length, reach.length, step reach == reach, valid.contains 133); verts.map (col 133) = [0,1,1,2,2,1,1] ∧ summarize edges = (8,8,true,true) ∧ summarize ext = (4,4,true,true) := by
  decide +kernel
