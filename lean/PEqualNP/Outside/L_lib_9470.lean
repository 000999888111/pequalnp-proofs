import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_9470 :
    let edges : List (Nat × Nat) := [(0,1),(0,5),(1,2),(1,4),(1,6),(1,7),(1,8),(2,3),(2,4),(2,6),(4,6),(5,6),(6,7),(6,8),(7,8)]; let vertices := List.range 9; let adjacent := fun (u v : Nat) => edges.contains (min u v, max u v); let reach := fun (removed : List Nat) (start : Nat) => let allowed := vertices.filter (fun v => !(removed.contains v)); vertices.foldl (fun (found : List Nat) _ => allowed.filter (fun v => found.contains v || found.any (adjacent v))) [start]; reach [] 0 = [0,1,2,3,4,5,6,7,8] ∧ reach [1] 0 = [0,2,3,4,5,6,7,8] ∧ reach [6] 0 = [0,1,2,3,4,5,7,8] ∧ reach [1,6] 0 = [0,5] ∧ reach [1,6] 2 = [2,3,4] ∧ reach [1,6] 7 = [7,8] := by
  decide +kernel
