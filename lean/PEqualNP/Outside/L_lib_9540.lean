import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9540 :
    let edges : List (Nat × Nat) := [(0,2),(0,5),(0,8),(1,3),(1,4),(1,7),(2,5),(2,7),(4,5),(4,6),(4,7),(4,8),(5,6),(5,7),(5,8)]; let vertices := List.range 9; let adjacent := fun (u v : Nat) => edges.contains (min u v, max u v); let reach := fun (removed : List Nat) (start : Nat) => let allowed := vertices.filter (fun v => !(removed.contains v)); vertices.foldl (fun (found : List Nat) _ => allowed.filter (fun v => found.contains v || found.any (adjacent v))) [start]; reach [] 0 = [0,1,2,3,4,5,6,7,8] ∧ reach [4] 0 = [0,1,2,3,5,6,7,8] ∧ reach [7] 0 = [0,1,2,3,4,5,6,8] ∧ reach [4,7] 0 = [0,2,5,6,8] ∧ reach [4,7] 1 = [1,3] := by
  decide +kernel
