import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9416 :
    let edges : List (Nat × Nat) := [(0,2),(0,5),(1,2),(1,6),(2,4),(3,6),(4,5),(5,6)]; let vertices := List.range 7; let adjacent := fun (u v : Nat) => edges.contains (min u v, max u v); let reach := fun (removed : List Nat) (start : Nat) => let allowed := vertices.filter (fun v => !(removed.contains v)); vertices.foldl (fun (found : List Nat) _ => allowed.filter (fun v => found.contains v || found.any (adjacent v))) [start]; reach [] 0 = [0,1,2,3,4,5,6] ∧ reach [6] 0 = [0,1,2,4,5] ∧ reach [6] 3 = [3] := by
  decide +kernel
