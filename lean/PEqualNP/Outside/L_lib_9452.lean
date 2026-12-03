import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9452 :
    let edges : List (Nat × Nat) := [(0,2),(0,7),(0,8),(1,2),(1,4),(1,6),(2,6),(2,7),(3,4),(3,5),(4,5),(6,8)]; let vertices := List.range 9; let adjacent := fun (u v : Nat) => edges.contains (min u v, max u v); let reach := fun (removed : List Nat) (start : Nat) => let allowed := vertices.filter (fun v => !(removed.contains v)); vertices.foldl (fun (found : List Nat) _ => allowed.filter (fun v => found.contains v || found.any (adjacent v))) [start]; reach [] 0 = [0,1,2,3,4,5,6,7,8] ∧ reach [2] 0 = [0,1,3,4,5,6,7,8] ∧ reach [6] 0 = [0,1,2,3,4,5,7,8] ∧ reach [2,6] 0 = [0,7,8] ∧ reach [2,6] 1 = [1,3,4,5] := by
  decide +kernel
