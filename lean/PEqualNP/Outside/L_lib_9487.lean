import PEqualNP.Defs

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem PEqualNP.Outside.L_lib_9487 :
    let edges : List (Nat × Nat) := [(0,3),(0,6),(0,8),(1,3),(1,4),(2,6),(2,7),(2,8),(3,4),(3,7),(4,6),(5,7),(5,8)]; let vertices := List.range 9; let adjacent := fun (u v : Nat) => edges.contains (min u v, max u v); let reach := fun (removed : List Nat) (start : Nat) => let allowed := vertices.filter (fun v => !(removed.contains v)); vertices.foldl (fun (found : List Nat) _ => allowed.filter (fun v => found.contains v || found.any (adjacent v))) [start]; reach [] 0 = [0,1,2,3,4,5,6,7,8] ∧ reach [3] 0 = [0,1,2,4,5,6,7,8] ∧ reach [6] 0 = [0,1,2,3,4,5,7,8] ∧ reach [3,6] 0 = [0,2,5,7,8] ∧ reach [3,6] 1 = [1,4] := by
  decide +kernel
