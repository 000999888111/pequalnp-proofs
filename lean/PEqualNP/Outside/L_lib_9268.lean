import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9268 :
    let edges : List (Nat × Nat) := [(0,2),(1,4),(1,6),(1,7),(2,3),(3,7),(5,6)]; let vertices := List.range 8; let adjacent := fun (u v : Nat) => edges.contains (min u v, max u v); let reach := fun (removed : List Nat) (start : Nat) => let allowed := vertices.filter (fun v => !(removed.contains v)); vertices.foldl (fun (found : List Nat) _ => allowed.filter (fun v => found.contains v || found.any (adjacent v))) [start]; reach [] 0 = [0,1,2,3,4,5,6,7] ∧ reach [3] 0 = [0,2] ∧ reach [3] 1 = [1,4,5,6,7] := by
  decide +kernel
