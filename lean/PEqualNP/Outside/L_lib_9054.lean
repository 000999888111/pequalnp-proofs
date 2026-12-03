import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9054 :
    let edges : List (Nat × Nat) := [(0,2),(0,5),(0,6),(1,3),(1,5),(2,5),(3,4),(4,5),(5,6)]; let ext := (3,5) :: edges; let verts := List.range 7; let col := fun (x i : Nat) => if i == 0 then 0 else if i == 1 then 1 else x / 3 ^ (i-2) % 3; let near := fun (x y : Nat) => (verts.filter (fun j => col x j != col y j)).length == 1; let summarize := fun (g : List (Nat × Nat)) => let valid := (List.range 243).filter (fun x => g.all (fun e => col x e.1 != col x e.2)); let step := fun (s : List Nat) => valid.filter (fun y => s.contains y || s.any (fun x => near x y)); let reach := (List.range 2).foldl (fun (s : List Nat) _ => step s) [145]; (valid.length, reach.length, step reach == reach, valid.contains 145); verts.map (col 145) = [0,1,1,0,1,2,1] ∧ summarize edges = (3,3,true,true) ∧ summarize ext = (1,1,true,true) := by
  decide +kernel
