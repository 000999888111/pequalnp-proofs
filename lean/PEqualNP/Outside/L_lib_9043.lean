import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_9043 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,5),(1,2),(1,6),(2,5),(2,6),(3,6),(4,6),(5,6)]; let ext := (2,3) :: edges; let verts := List.range 7; let col := fun (x i : Nat) => if i == 0 then 0 else if i == 1 then 1 else x / 3 ^ (i-2) % 3; let near := fun (x y : Nat) => (verts.filter (fun j => col x j != col y j)).length == 1; let summarize :=  fun (g : List (Nat × Nat)) => let valid := (List.range 243).filter (fun x => g.all (fun e => col x e.1 != col x e.2)); let step := fun (s : List Nat) => valid.filter (fun y => s.contains y || s.any (fun x => near x y)); let reach := (List.range 2).foldl (fun (s : List Nat) _ => step s) [41]; (valid.length, reach.length, step reach == reach, valid.contains 41); verts.map (col 41) = [0,1,2,1,1,1,0] ∧ summarize edges = (4,4,true,true) ∧ summarize ext = (2,2,true,true) := by
  decide +kernel
