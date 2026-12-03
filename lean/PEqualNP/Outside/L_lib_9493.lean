import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9493 :
    let edges : List (Nat × Nat) := [(0,6),(1,3),(1,4),(1,5),(2,3),(2,5),(3,4),(3,6),(3,7),(4,7),(5,7),(6,7),(6,8),(7,8)]; let vertices := List.range 9; let adjacent := fun (u v : Nat) => edges.contains (min u v, max u v); let reach := fun (removed : List Nat) (start : Nat) => let allowed := vertices.filter (fun v => !(removed.contains v)); vertices.foldl (fun (found : List Nat) _ => allowed.filter (fun v => found.contains v || found.any (adjacent v))) [start]; reach [] 0 = [0,1,2,3,4,5,6,7,8] ∧ reach [3] 0 = [0,1,2,4,5,6,7,8] ∧ reach [7] 0 = [0,1,2,3,4,5,6,8] ∧ reach [3,7] 0 = [0,6,8] ∧ reach [3,7] 1 = [1,2,4,5] := by
  decide +kernel
