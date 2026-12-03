import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9432 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,5),(1,2),(1,4),(1,5),(2,4),(3,5)]; let vertices := List.range 6; let adjacent := fun (u v : Nat) => edges.contains (min u v, max u v); let reach := fun (removed : List Nat) (start : Nat) => let allowed := vertices.filter (fun v => !(removed.contains v)); vertices.foldl (fun (found : List Nat) _ => allowed.filter (fun v => found.contains v || found.any (adjacent v))) [start]; reach [] 0 = [0,1,2,3,4,5] ∧ reach [5] 0 = [0,1,2,4] ∧ reach [5] 3 = [3] := by
  decide +kernel
