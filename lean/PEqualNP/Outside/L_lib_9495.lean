import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9495 :
    let edges : List (Nat × Nat) := [(0,1),(0,4),(1,4),(1,6),(1,7),(2,3),(2,4),(3,5),(3,6),(4,7),(5,7),(5,8)]; let vertices := List.range 9; let adjacent := fun (u v : Nat) => edges.contains (min u v, max u v); let reach := fun (removed : List Nat) (start : Nat) => let allowed := vertices.filter (fun v => !(removed.contains v)); vertices.foldl (fun (found : List Nat) _ => allowed.filter (fun v => found.contains v || found.any (adjacent v))) [start]; reach [] 0 = [0,1,2,3,4,5,6,7,8] ∧ reach [3] 0 = [0,1,2,4,5,6,7,8] ∧ reach [7] 0 = [0,1,2,3,4,5,6,8] ∧ reach [3,7] 0 = [0,1,2,4,6] ∧ reach [3,7] 5 = [5,8] := by
  decide +kernel
