import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9550 :
    let edges : List (Nat × Nat) := [(0,1),(0,3),(0,4),(0,5),(0,8),(2,5),(2,6),(2,7),(3,7),(4,5),(5,6),(6,7),(7,8)]; let vertices := List.range 9; let adjacent := fun (u v : Nat) => edges.contains (min u v, max u v); let reach := fun (removed : List Nat) (start : Nat) => let allowed := vertices.filter (fun v => !(removed.contains v)); vertices.foldl (fun (found : List Nat) _ => allowed.filter (fun v => found.contains v || found.any (adjacent v))) [start]; reach [] 0 = [0,1,2,3,4,5,6,7,8] ∧ reach [5] 0 = [0,1,2,3,4,6,7,8] ∧ reach [7] 0 = [0,1,2,3,4,5,6,8] ∧ reach [5,7] 0 = [0,1,3,4,8] ∧ reach [5,7] 2 = [2,6] := by
  decide +kernel
