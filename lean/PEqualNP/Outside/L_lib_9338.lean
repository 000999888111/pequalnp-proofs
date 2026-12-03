import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9338 :
    let edges : List (Nat × Nat) := [(0,7),(1,2),(1,5),(1,7),(2,3),(2,5),(2,6),(2,7),(3,4),(4,7)]; let vertices := List.range 8; let adjacent := fun (u v : Nat) => edges.contains (min u v, max u v); let reach := fun (removed : List Nat) (start : Nat) => let allowed := vertices.filter (fun v => !(removed.contains v)); vertices.foldl (fun (found : List Nat) _ => allowed.filter (fun v => found.contains v || found.any (adjacent v))) [start]; reach [] 0 = [0,1,2,3,4,5,6,7] ∧ reach [2] 0 = [0,1,3,4,5,7] ∧ reach [2] 6 = [6] := by
  decide +kernel
