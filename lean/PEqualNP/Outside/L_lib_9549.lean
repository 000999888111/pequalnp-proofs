import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9549 :
    let edges : List (Nat × Nat) := [(0,3),(0,4),(0,6),(1,2),(1,3),(2,5),(2,6),(2,8),(3,4),(3,5),(3,8),(4,6),(4,7),(5,6),(5,8),(6,7)]; let vertices := List.range 9; let adjacent := fun (u v : Nat) => edges.contains (min u v, max u v); let reach := fun (removed : List Nat) (start : Nat) => let allowed := vertices.filter (fun v => !(removed.contains v)); vertices.foldl (fun (found : List Nat) _ => allowed.filter (fun v => found.contains v || found.any (adjacent v))) [start]; reach [] 0 = [0,1,2,3,4,5,6,7,8] ∧ reach [3] 0 = [0,1,2,4,5,6,7,8] ∧ reach [6] 0 = [0,1,2,3,4,5,7,8] ∧ reach [3,6] 0 = [0,4,7] ∧ reach [3,6] 1 = [1,2,5,8] := by
  decide +kernel
