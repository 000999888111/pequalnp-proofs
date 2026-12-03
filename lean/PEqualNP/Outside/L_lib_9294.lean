import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9294 :
    let edges : List (Nat × Nat) := [(0,1),(0,5),(2,4),(2,6),(3,5),(3,6),(4,5),(4,7),(5,6),(5,7)]; let vertices := List.range 8; let adjacent := fun (u v : Nat) => edges.contains (min u v, max u v); let reach := fun (removed : List Nat) (start : Nat) => let allowed := vertices.filter (fun v => !(removed.contains v)); vertices.foldl (fun (found : List Nat) _ => allowed.filter (fun v => found.contains v || found.any (adjacent v))) [start]; reach [] 0 = [0,1,2,3,4,5,6,7] ∧ reach [5] 0 = [0,1] ∧ reach [5] 2 = [2,3,4,6,7] := by
  decide +kernel
