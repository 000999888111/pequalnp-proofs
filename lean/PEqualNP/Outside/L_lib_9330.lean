import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9330 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,6),(1,3),(1,6),(2,3),(2,4),(3,6),(3,7),(5,6),(5,7)]; let vertices := List.range 8; let adjacent := fun (u v : Nat) => edges.contains (min u v, max u v); let reach := fun (removed : List Nat) (start : Nat) => let allowed := vertices.filter (fun v => !(removed.contains v)); vertices.foldl (fun (found : List Nat) _ => allowed.filter (fun v => found.contains v || found.any (adjacent v))) [start]; reach [] 0 = [0,1,2,3,4,5,6,7] ∧ reach [2] 0 = [0,1,3,5,6,7] ∧ reach [2] 4 = [4] := by
  decide +kernel
