import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9403 :
    let edges : List (Nat × Nat) := [(0,2),(1,4),(1,5),(2,4),(2,5),(3,4),(3,6),(4,7)]; let vertices := List.range 8; let adjacent := fun (u v : Nat) => edges.contains (min u v, max u v); let reach := fun (removed : List Nat) (start : Nat) => let allowed := vertices.filter (fun v => !(removed.contains v)); vertices.foldl (fun (found : List Nat) _ => allowed.filter (fun v => found.contains v || found.any (adjacent v))) [start]; reach [] 0 = [0,1,2,3,4,5,6,7] ∧ reach [4] 0 = [0,1,2,5] ∧ reach [4] 3 = [3,6] ∧ reach [4] 7 = [7] := by
  decide +kernel
