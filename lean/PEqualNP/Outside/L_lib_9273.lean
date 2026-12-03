import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9273 :
    let edges : List (Nat × Nat) := [(0,2),(0,3),(1,4),(2,5),(4,5)]; let vertices := List.range 6; let adjacent := fun (u v : Nat) => edges.contains (min u v, max u v); let reach := fun (removed : List Nat) (start : Nat) => let allowed := vertices.filter (fun v => !(removed.contains v)); vertices.foldl (fun (found : List Nat) _ => allowed.filter (fun v => found.contains v || found.any (adjacent v))) [start]; reach [] 0 = [0,1,2,3,4,5] ∧ reach [2] 0 = [0,3] ∧ reach [2] 1 = [1,4,5] := by
  decide +kernel
