import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9281 :
    let edges : List (Nat × Nat) := [(0,6),(0,7),(0,8),(1,5),(2,5),(2,6),(2,7),(2,8),(3,5),(3,6),(4,5)]; let left := List.range 5; let right := (List.range 4).map (fun i => i + 5); let subs := (List.range 32).map (fun m => left.filter (fun u => m / 2 ^ u % 2 == 1)); let nbr := fun (g : List (Nat × Nat)) (s : List Nat) => right.filter (fun v => s.any (fun u => g.contains (u,v))); let score := fun (g : List (Nat × Nat)) (s : List Nat) => s.length - (nbr g s).length; let census := fun (g : List (Nat × Nat)) => let values := subs.map (score g); let best := values.foldl max 0; (best,(values.filter (fun x => x == best)).length); census edges = (1,3) ∧ nbr edges [1,4] = [5] ∧ score edges [1,4] = 1 := by
  decide +kernel
