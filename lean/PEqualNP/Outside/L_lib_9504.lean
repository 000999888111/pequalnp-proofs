import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9504 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,4),(0,8),(1,2),(1,4),(1,5),(1,7),(1,8),(2,3),(2,5),(2,6),(3,4),(3,6),(4,5),(4,7),(4,8),(5,7),(5,8)]; let vertices := List.range 9; let adjacent := fun (u v : Nat) => edges.contains (min u v, max u v); let reach := fun (removed : List Nat) (start : Nat) => let allowed := vertices.filter (fun v => !(removed.contains v)); vertices.foldl (fun (found : List Nat) _ => allowed.filter (fun v => found.contains v || found.any (adjacent v))) [start]; reach [] 0 = [0,1,2,3,4,5,6,7,8] ∧ reach [2] 0 = [0,1,3,4,5,6,7,8] ∧ reach [4] 0 = [0,1,2,3,5,6,7,8] ∧ reach [2,4] 0 = [0,1,5,7,8] ∧ reach [2,4] 3 = [3,6] := by
  decide +kernel
