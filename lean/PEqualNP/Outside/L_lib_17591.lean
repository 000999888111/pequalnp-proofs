import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_17591 : (let edges : List (Nat × Nat) := [(0,3),(0,6),(0,9),(1,3),(1,5),(1,10),(2,4),(2,5),(2,7),(2,11),(3,7),(3,11),(4,5),(4,7),(4,8),(4,9),(4,10),(4,11),(5,6),(5,10),(6,11),(7,11),(8,11),(9,10),(10,11)]; let x : List Int := [-1,-2,-2,0,3,-2,2,1,1,-3,0,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [2,3,4,7,8,9]; let right : List Nat := [1,2,5,6,9,11]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 12) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (318 : Int) ∧ bh 3 = (527 : Int) ∧ bh 2 < bh 3 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 12 ∧ boundary right = 15 ∧ boundary left < boundary right) := by
  decide +kernel
