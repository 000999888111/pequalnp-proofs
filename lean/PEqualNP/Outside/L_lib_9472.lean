import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem PEqualNP.Outside.L_lib_9472 : (let edges : List (Nat × Nat) := [(0,5),(1,5),(1,7),(2,5),(2,8),(2,9),(3,5),(3,6),(3,7),(3,8),(3,9),(4,5),(4,7)]; let left := List.range 5; let right := (List.range 5).map (fun i => i + 5); let subs := (List.range 32).map (fun m => left.filter (fun u => m / 2 ^ u % 2 == 1)); let nbr := fun (g : List (Nat × Nat)) (s : List Nat) => right.filter (fun v => s.any (fun u => g.contains (u,v))); let score := fun (g : List (Nat × Nat)) (s : List Nat) => s.length - (nbr g s).length; let census := fun (g : List (Nat × Nat)) => let values := subs.map (score g); let best := values.foldl max 0; (best,(values.filter (fun x => x == best)).length); let ext := (0,6) :: edges; let m : List (Nat × Nat) := [(1,7),(2,9),(3,6),(4,5)]; let path : List Nat := [0,6,3,8]; let ps := (path.zip path.tail).map (fun z => (min z.1 z.2,max z.1 z.2)); let next := m.filter (fun e => !ps.contains e) ++ ps.filter (fun e => !m.contains e); let valid := fun (g z : List (Nat × Nat)) => z.all (fun e => g.contains e) && (z.flatMap (fun e => [e.1,e.2])).eraseDups.length == 2*z.length; census edges = (1,1) ∧ census ext = (0,32) ∧ valid edges m = true ∧ m.length = 4 ∧ path.eraseDups = path ∧ ps.all (fun e => ext.contains e) = true ∧ (List.range ps.length).all (fun i => m.contains (ps.getD i (0,0)) == (i % 2 == 1)) = true ∧ ps.contains (0,6) = true ∧ valid ext next = true ∧ next.length = 5) := by
  first
  | decide +kernel
  | (dsimp only; decide +kernel)
  | decide
  | (dsimp only; decide)
  | rfl
