import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9423 :
    let edges : List (Nat × Nat) := [(0,1),(1,4),(2,6),(2,7),(3,4),(3,6),(3,7),(5,6)]; let vertices := List.range 8; let adjacent := fun (u v : Nat) => edges.contains (min u v, max u v); let reach := fun (removed : List Nat) (start : Nat) => let allowed := vertices.filter (fun v => !(removed.contains v)); vertices.foldl (fun (found : List Nat) _ => allowed.filter (fun v => found.contains v || found.any (adjacent v))) [start]; reach [] 0 = [0,1,2,3,4,5,6,7] ∧ reach [6] 0 = [0,1,2,3,4,7] ∧ reach [6] 5 = [5] := by
  decide +kernel
