import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_17730 : (let edges : List (Nat × Nat) := [(0,1),(0,6),(0,7),(0,10),(0,11),(1,2),(1,4),(1,5),(1,6),(1,7),(1,9),(1,11),(2,7),(2,10),(2,12),(3,5),(3,7),(3,8),(3,9),(3,10),(3,11),(4,8),(4,12),(5,6),(5,7),(5,9),(5,12),(6,7),(6,8),(6,9),(6,11),(6,12),(7,12),(8,9),(8,10),(8,12),(9,10),(9,12),(11,12)]; let x : List Int := [0,-1,-2,3,-2,0,3,1,0,-2,-2,2,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,1,4,6,7,11]; let right : List Nat := [0,2,4,7,9,10]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 13) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 3 = (521 : Int) ∧ bh 4 = (789 : Int) ∧ bh 3 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 16 ∧ boundary right = 21 ∧ boundary left < boundary right) := by
  decide +kernel
