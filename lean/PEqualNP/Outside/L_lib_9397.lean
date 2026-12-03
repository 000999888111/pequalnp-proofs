import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9397 :
    let edges : List (Nat × Nat) := [(0,1),(0,3),(0,4),(0,6),(1,2),(1,4),(1,6),(2,3),(2,4),(2,6),(3,4),(4,5)]; let vertices := List.range 7; let adjacent := fun (u v : Nat) => edges.contains (min u v, max u v); let reach := fun (removed : List Nat) (start : Nat) => let allowed := vertices.filter (fun v => !(removed.contains v)); vertices.foldl (fun (found : List Nat) _ => allowed.filter (fun v => found.contains v || found.any (adjacent v))) [start]; reach [] 0 = [0,1,2,3,4,5,6] ∧ reach [4] 0 = [0,1,2,3,6] ∧ reach [4] 5 = [5] := by
  decide +kernel
