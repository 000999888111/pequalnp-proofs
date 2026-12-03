import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_9179 :
    let edges : List (Nat × Nat) := [(0,6),(0,7),(1,7),(1,9),(2,7),(3,7),(4,6),(4,9),(5,6),(5,8),(5,9)]; let left := List.range 6; let right := (List.range 4).map (fun i => i + 6); let subs := (List.range 64).map (fun m => left.filter (fun u => m / 2 ^ u % 2 == 1)); let nbr := fun (g : List (Nat × Nat)) (s : List Nat) => right.filter (fun v => s.any (fun u => g.contains (u,v))); let score := fun (g : List (Nat × Nat)) (s : List Nat) => s.length - (nbr g s).length; let census := fun (g : List (Nat × Nat)) => let values := subs.map (score g); let best := values.foldl max 0; (best,(values.filter (fun x => x == best)).length); census edges = (2,2) ∧ nbr edges [0,1,2,3,4] = [6,7,9] ∧ score edges [0,1,2,3,4] = 2 := by
  decide +kernel
