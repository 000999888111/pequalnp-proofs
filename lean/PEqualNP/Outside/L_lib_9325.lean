import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9325 :
    let edges : List (Nat × Nat) := [(0,6),(0,7),(0,9),(0,10),(1,7),(2,7),(3,7),(3,8),(4,6),(4,8),(5,7),(5,8),(5,9),(5,10)]; let left := List.range 6; let right := (List.range 5).map (fun i => i + 6); let subs := (List.range 64).map (fun m => left.filter (fun u => m / 2 ^ u % 2 == 1)); let nbr := fun (g : List (Nat × Nat)) (s : List Nat) => right.filter (fun v => s.any (fun u => g.contains (u,v))); let score := fun (g : List (Nat × Nat)) (s : List Nat) => s.length - (nbr g s).length; let census := fun (g : List (Nat × Nat)) => let values := subs.map (score g); let best := values.foldl max 0; (best,(values.filter (fun x => x == best)).length); census edges = (1,4) ∧ nbr edges [1,2] = [7] ∧ score edges [1,2] = 1 := by
  decide +kernel
