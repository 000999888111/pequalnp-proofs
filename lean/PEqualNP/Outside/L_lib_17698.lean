import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_17698 : (let edges : List (Nat × Nat) := [(0,4),(0,5),(0,8),(1,4),(1,10),(1,11),(2,8),(3,10),(4,10),(5,6),(5,9),(5,10),(6,11),(7,8),(9,10),(9,11),(10,11)]; let x : List Int := [3,2,3,0,-1,-3,-3,-3,0,-1,1,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,3,5,9,10,11]; let right : List Nat := [0,5,8,9,10,11]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 12) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 3 = (587 : Int) ∧ bh 4 = (970 : Int) ∧ bh 3 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 7 ∧ boundary right = 9 ∧ boundary left < boundary right) := by
  decide +kernel
