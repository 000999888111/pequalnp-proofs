import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_17746 : (let edges : List (Nat × Nat) := [(0,2),(0,4),(0,5),(0,9),(0,10),(1,8),(1,10),(2,4),(2,5),(2,12),(3,4),(3,5),(3,6),(3,8),(3,12),(4,5),(4,6),(4,8),(4,9),(4,10),(4,11),(5,6),(5,9),(5,11),(6,8),(6,10),(6,12),(7,12),(8,9),(8,11),(8,12),(9,11),(9,12),(10,11),(10,12),(11,12)]; let x : List Int := [2,1,0,1,-3,3,-3,-3,2,-2,-2,3,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [1,6,7,8,9,12]; let right : List Nat := [1,2,3,8,9,12]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 13) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (660 : Int) ∧ bh 3 = (1028 : Int) ∧ bh 2 < bh 3 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 16 ∧ boundary right = 18 ∧ boundary left < boundary right) := by
  decide +kernel
