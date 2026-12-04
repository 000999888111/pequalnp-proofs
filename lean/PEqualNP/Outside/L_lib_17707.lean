import PEqualNP.Defs

set_option synthInstance.maxSize 200000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_lib_17707 :
  let edges : List (Nat × Nat) := [(0,1),(0,5),(0,6),(0,13),(1,2),(1,4),(1,7),(1,8),(1,11),(1,12),(2,8),(2,13),(3,5),(3,6),(3,11),(3,12),(4,6),(4,7),(4,9),(4,10),(4,11),(4,13),(5,6),(5,10),(5,11),(5,12),(5,13),(6,7),(6,8),(6,12),(6,13),(7,9),(7,11),(8,9),(8,10),(8,11),(9,11),(9,13),(10,12),(10,13),(11,13)]; let x : List Int := [2,-1,3,3,1,-3,-3,1,-3,-1,0,0,-3,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,8,9,10,11,12,13]; let right : List Nat := [0,2,4,5,8,10,11]; let sizeOK := fun (s : List Nat) => s.length = 7 ∧ s.Nodup ∧ s.all (fun v => v < 14) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (627 : Int) ∧ bh 4 = (1479 : Int) ∧ bh 2 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 23 ∧ boundary right = 24 ∧ boundary left < boundary right := by
  decide +kernel
