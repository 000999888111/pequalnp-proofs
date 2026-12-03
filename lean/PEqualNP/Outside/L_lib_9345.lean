import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9345 :
    let edges : List (Nat × Nat) := [(0,5),(0,8),(1,6),(1,7),(1,8),(2,6),(2,7),(3,7),(4,6),(4,7),(4,8)]; let left := List.range 5; let right := (List.range 4).map (fun i => i + 5); let subs := (List.range 32).map (fun m => left.filter (fun u => m / 2 ^ u % 2 == 1)); let nbr := fun (g : List (Nat × Nat)) (s : List Nat) => right.filter (fun v => s.any (fun u => g.contains (u,v))); let score := fun (g : List (Nat × Nat)) (s : List Nat) => s.length - (nbr g s).length; let census := fun (g : List (Nat × Nat)) => let values := subs.map (score g); let best := values.foldl max 0; (best,(values.filter (fun x => x == best)).length); census edges = (1,2) ∧ nbr edges [1,2,3,4] = [6,7,8] ∧ score edges [1,2,3,4] = 1 := by
  decide +kernel
