import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_9515 :
    let edges : List (Nat × Nat) := [(0,7),(1,6),(1,7),(1,9),(2,7),(3,5),(3,6),(3,9),(4,8),(4,9)]; let left := List.range 5; let right := (List.range 5).map (fun i => i + 5); let subs := (List.range 32).map (fun m => left.filter (fun u => m / 2 ^ u % 2 == 1)); let nbr := fun (g : List (Nat × Nat)) (s : List Nat) => right.filter (fun v => s.any (fun u => g.contains (u,v))); let score := fun (g : List (Nat × Nat)) (s : List Nat) => s.length - (nbr g s).length; let census := fun (g : List (Nat × Nat)) => let values := subs.map (score g); let best := values.foldl max 0; (best,(values.filter (fun x => x == best)).length); let ext := (2,6) :: edges; let m : List (Nat × Nat) := [(1,9),(2,7),(3,6),(4,8)]; let path : List Nat := [0,7,2,6,3,5]; let ps := (path.zip path.tail).map (fun z => (min z.1 z.2,max z.1 z.2)); let next := m.filter (fun e => !ps.contains e) ++ ps.filter (fun e => !m.contains e); let valid := fun (g z : List (Nat × Nat)) => z.all (fun e => g.contains e) && (z.flatMap (fun e => [e.1,e.2])).eraseDups.length == 2*z.length; census edges = (1,1) ∧ census ext = (0,32) ∧ valid edges m = true ∧ m.length = 4 ∧ path.eraseDups = path ∧ ps.all (fun e => ext.contains e) = true ∧ (List.range ps.length).all (fun i => m.contains (ps.getD i (0,0)) == (i % 2 == 1)) = true ∧ ps.contains (2,6) = true ∧ valid ext next = true ∧ next.length = 5 := by
  decide +kernel
