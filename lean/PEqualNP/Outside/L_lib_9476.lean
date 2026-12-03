import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9476 :
    let edges : List (Nat × Nat) := [(0,2),(0,3),(0,4),(0,5),(0,7),(1,2),(2,3),(2,6),(3,5),(3,7),(4,5),(5,7)]; let vertices := List.range 8; let adjacent := fun (u v : Nat) => edges.contains (min u v, max u v); let reach := fun (removed : List Nat) (start : Nat) => let allowed := vertices.filter (fun v => !(removed.contains v)); vertices.foldl (fun (found : List Nat) _ => allowed.filter (fun v => found.contains v || found.any (adjacent v))) [start]; reach [] 0 = [0,1,2,3,4,5,6,7] ∧ reach [0] 1 = [1,2,3,4,5,6,7] ∧ reach [3] 0 = [0,1,2,4,5,6,7] ∧ reach [0,3] 1 = [1,2,6] ∧ reach [0,3] 4 = [4,5,7] := by
  decide +kernel
