import PEqualNP.Defs

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_9311 : let edges : List (Nat × Nat) := [(0,1),(0,4),(0,5),(1,2),(1,5),(3,4),(4,5)]; let vertices := List.range 6; let adjacent := fun (u v : Nat) => edges.contains (min u v, max u v); let reach := fun (removed : List Nat) (start : Nat) => let allowed := vertices.filter (fun v => !(removed.contains v)); vertices.foldl (fun (found : List Nat) _ => allowed.filter (fun v => found.contains v || found.any (adjacent v))) [start]; reach [] 0 = [0,1,2,3,4,5] ∧ reach [1] 0 = [0,3,4,5] ∧ reach [1] 2 = [2] := by
  set_option synthInstance.maxSize 16384 in
    decide +kernel
