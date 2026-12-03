import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_9509 :
    let edges : List (Nat × Nat) := [(0,6),(1,7),(2,7),(2,9),(3,9),(4,6),(4,7),(4,8),(4,10),(5,6),(5,7),(5,9)]; let left := List.range 6; let right := (List.range 5).map (fun i => i + 6); let subs := (List.range 64).map (fun m => left.filter (fun u => m / 2 ^ u % 2 == 1)); let nbr := fun (g : List (Nat × Nat)) (s : List Nat) => right.filter (fun v => s.any (fun u => g.contains (u,v))); let score := fun (g : List (Nat × Nat)) (s : List Nat) => s.length - (nbr g s).length; let census := fun (g : List (Nat × Nat)) => let values := subs.map (score g); let best := values.foldl max 0; (best,(values.filter (fun x => x == best)).length); let ext := (3,10) :: edges; let m : List (Nat × Nat) := [(1,7),(2,9),(4,10),(5,6)]; let path : List Nat := [3,10,4,8]; let ps := (path.zip path.tail).map (fun z => (min z.1 z.2,max z.1 z.2)); let next := m.filter (fun e => !ps.contains e) ++ ps.filter (fun e => !m.contains e); let valid := fun (g z : List (Nat × Nat)) => z.all (fun e => g.contains e) && (z.flatMap (fun e => [e.1,e.2])).eraseDups.length == 2*z.length; census edges = (2,1) ∧ census ext = (1,3) ∧ valid edges m = true ∧ m.length = 4 ∧ path.eraseDups = path ∧ ps.all (fun e => ext.contains e) = true ∧ (List.range ps.length).all (fun i => m.contains (ps.getD i (0,0)) == (i % 2 == 1)) = true ∧ ps.contains (3,10) = true ∧ valid ext next = true ∧ next.length = 5 := by
  decide +kernel
