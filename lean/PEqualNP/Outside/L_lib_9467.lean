import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9467 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,5),(1,4),(1,6),(1,7),(2,5),(3,5),(3,6),(3,8),(4,7),(5,6),(6,7),(6,8),(7,8)]; let vertices := List.range 9; let adjacent := fun (u v : Nat) => edges.contains (min u v, max u v); let reach := fun (removed : List Nat) (start : Nat) => let allowed := vertices.filter (fun v => !(removed.contains v)); vertices.foldl (fun (found : List Nat) _ => allowed.filter (fun v => found.contains v || found.any (adjacent v))) [start]; reach [] 0 = [0,1,2,3,4,5,6,7,8] ∧ reach [1] 0 = [0,2,3,4,5,6,7,8] ∧ reach [5] 0 = [0,1,2,3,4,6,7,8] ∧ reach [1,5] 0 = [0,2] ∧ reach [1,5] 3 = [3,4,6,7,8] := by
  decide +kernel
