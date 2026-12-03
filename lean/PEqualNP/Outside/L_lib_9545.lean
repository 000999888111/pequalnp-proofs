import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9545 :
    let edges : List (Nat × Nat) := [(0,1),(0,4),(0,7),(1,2),(1,8),(3,8),(4,5),(4,7),(4,8),(5,7),(6,8)]; let vertices := List.range 9; let adjacent := fun (u v : Nat) => edges.contains (min u v, max u v); let reach := fun (removed : List Nat) (start : Nat) => let allowed := vertices.filter (fun v => !(removed.contains v)); vertices.foldl (fun (found : List Nat) _ => allowed.filter (fun v => found.contains v || found.any (adjacent v))) [start]; reach [] 0 = [0,1,2,3,4,5,6,7,8] ∧ reach [0] 1 = [1,2,3,4,5,6,7,8] ∧ reach [4] 0 = [0,1,2,3,5,6,7,8] ∧ reach [0,4] 1 = [1,2,3,6,8] ∧ reach [0,4] 5 = [5,7] := by
  decide +kernel
