import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9542 :
    let edges : List (Nat × Nat) := [(0,3),(0,5),(0,6),(1,4),(1,8),(2,5),(2,6),(2,7),(3,8),(4,5),(4,8),(5,7),(6,8),(7,8)]; let vertices := List.range 9; let adjacent := fun (u v : Nat) => edges.contains (min u v, max u v); let reach := fun (removed : List Nat) (start : Nat) => let allowed := vertices.filter (fun v => !(removed.contains v)); vertices.foldl (fun (found : List Nat) _ => allowed.filter (fun v => found.contains v || found.any (adjacent v))) [start]; reach [] 0 = [0,1,2,3,4,5,6,7,8] ∧ reach [5] 0 = [0,1,2,3,4,6,7,8] ∧ reach [8] 0 = [0,1,2,3,4,5,6,7] ∧ reach [5,8] 0 = [0,2,3,6,7] ∧ reach [5,8] 1 = [1,4] := by
  decide +kernel
