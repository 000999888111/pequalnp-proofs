import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9525 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,5),(2,3),(2,5),(4,5),(4,6)]; let vertices := List.range 7; let adjacent := fun (u v : Nat) => edges.contains (min u v, max u v); let reach := fun (removed : List Nat) (start : Nat) => let allowed := vertices.filter (fun v => !(removed.contains v)); vertices.foldl (fun (found : List Nat) _ => allowed.filter (fun v => found.contains v || found.any (adjacent v))) [start]; reach [] 0 = [0,1,2,3,4,5,6] ∧ reach [0] 1 = [1,2,3,4,5,6] ∧ reach [5] 0 = [0,1,2,3,4,6] ∧ reach [0,5] 1 = [1,2,3] ∧ reach [0,5] 4 = [4,6] := by
  decide +kernel
