import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9461 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,4),(0,5),(0,8),(1,8),(2,3),(2,5),(2,6),(2,7),(3,4),(3,6),(6,7),(6,8)]; let vertices := List.range 9; let adjacent := fun (u v : Nat) => edges.contains (min u v, max u v); let reach := fun (removed : List Nat) (start : Nat) => let allowed := vertices.filter (fun v => !(removed.contains v)); vertices.foldl (fun (found : List Nat) _ => allowed.filter (fun v => found.contains v || found.any (adjacent v))) [start]; reach [] 0 = [0,1,2,3,4,5,6,7,8] ∧ reach [0] 1 = [1,2,3,4,5,6,7,8] ∧ reach [6] 0 = [0,1,2,3,4,5,7,8] ∧ reach [0,6] 1 = [1,8] ∧ reach [0,6] 2 = [2,3,4,5,7] := by
  decide +kernel
