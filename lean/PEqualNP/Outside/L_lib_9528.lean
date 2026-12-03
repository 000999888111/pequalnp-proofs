import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9528 :
    let edges : List (Nat × Nat) := [(0,2),(0,6),(1,2),(1,3),(1,6),(1,7),(1,8),(2,3),(2,8),(4,5),(4,6),(5,7),(6,7)]; let vertices := List.range 9; let adjacent := fun (u v : Nat) => edges.contains (min u v, max u v); let reach := fun (removed : List Nat) (start : Nat) => let allowed := vertices.filter (fun v => !(removed.contains v)); vertices.foldl (fun (found : List Nat) _ => allowed.filter (fun v => found.contains v || found.any (adjacent v))) [start]; reach [] 0 = [0,1,2,3,4,5,6,7,8] ∧ reach [6] 0 = [0,1,2,3,4,5,7,8] ∧ reach [7] 0 = [0,1,2,3,4,5,6,8] ∧ reach [6,7] 0 = [0,1,2,3,8] ∧ reach [6,7] 4 = [4,5] := by
  decide +kernel
