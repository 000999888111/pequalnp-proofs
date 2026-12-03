import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9513 :
    let edges : List (Nat × Nat) := [(0,3),(1,3),(1,4),(1,7),(1,8),(2,3),(3,6),(4,6),(4,7),(5,6),(5,8),(6,8)]; let vertices := List.range 9; let adjacent := fun (u v : Nat) => edges.contains (min u v, max u v); let reach := fun (removed : List Nat) (start : Nat) => let allowed := vertices.filter (fun v => !(removed.contains v)); vertices.foldl (fun (found : List Nat) _ => allowed.filter (fun v => found.contains v || found.any (adjacent v))) [start]; reach [] 0 = [0,1,2,3,4,5,6,7,8] ∧ reach [1] 0 = [0,2,3,4,5,6,7,8] ∧ reach [6] 0 = [0,1,2,3,4,5,7,8] ∧ reach [1,6] 0 = [0,2,3] ∧ reach [1,6] 4 = [4,7] ∧ reach [1,6] 5 = [5,8] := by
  decide +kernel
