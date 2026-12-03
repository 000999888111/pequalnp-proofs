import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9522 :
    let edges : List (Nat × Nat) := [(0,1),(0,3),(0,6),(1,2),(1,6),(3,4),(4,5),(5,6),(6,8),(7,8)]; let vertices := List.range 9; let adjacent := fun (u v : Nat) => edges.contains (min u v, max u v); let reach := fun (removed : List Nat) (start : Nat) => let allowed := vertices.filter (fun v => !(removed.contains v)); vertices.foldl (fun (found : List Nat) _ => allowed.filter (fun v => found.contains v || found.any (adjacent v))) [start]; reach [] 0 = [0,1,2,3,4,5,6,7,8] ∧ reach [0] 1 = [1,2,3,4,5,6,7,8] ∧ reach [5] 0 = [0,1,2,3,4,6,7,8] ∧ reach [0,5] 1 = [1,2,6,7,8] ∧ reach [0,5] 3 = [3,4] := by
  decide +kernel
