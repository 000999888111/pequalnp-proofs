import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9317 :
    let edges : List (Nat × Nat) := [(0,8),(1,9),(2,7),(2,8),(2,9),(2,10),(3,6),(3,9),(4,7),(4,8),(5,7)]; let left := List.range 6; let right := (List.range 5).map (fun i => i + 6); let subs := (List.range 64).map (fun m => left.filter (fun u => m / 2 ^ u % 2 == 1)); let nbr := fun (g : List (Nat × Nat)) (s : List Nat) => right.filter (fun v => s.any (fun u => g.contains (u,v))); let score := fun (g : List (Nat × Nat)) (s : List Nat) => s.length - (nbr g s).length; let census := fun (g : List (Nat × Nat)) => let values := subs.map (score g); let best := values.foldl max 0; (best,(values.filter (fun x => x == best)).length); census edges = (1,5) ∧ nbr edges [0,4,5] = [7,8] ∧ score edges [0,4,5] = 1 := by
  decide +kernel
