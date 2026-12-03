import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9501 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,4),(0,6),(1,2),(1,3),(1,5),(1,7),(3,6),(3,7),(4,6),(5,6)]; let vertices := List.range 8; let adjacent := fun (u v : Nat) => edges.contains (min u v, max u v); let reach := fun (removed : List Nat) (start : Nat) => let allowed := vertices.filter (fun v => !(removed.contains v)); vertices.foldl (fun (found : List Nat) _ => allowed.filter (fun v => found.contains v || found.any (adjacent v))) [start]; reach [] 0 = [0,1,2,3,4,5,6,7] ∧ reach [1] 0 = [0,2,3,4,5,6,7] ∧ reach [6] 0 = [0,1,2,3,4,5,7] ∧ reach [1,6] 0 = [0,2,4] ∧ reach [1,6] 3 = [3,7] ∧ reach [1,6] 5 = [5] := by
  decide +kernel
