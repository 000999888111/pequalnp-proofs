import PEqualNP.Defs

set_option synthInstance.maxSize 200000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_lib_14764 :
  let edges : List (Nat × Nat) := [(0,5),(0,10),(0,12),(0,13),(1,5),(1,7),(1,9),(1,10),(1,11),(2,5),(2,6),(2,12),(3,6),(3,8),(3,11),(3,12),(3,13),(4,10),(4,12),(4,13),(5,12),(6,7),(6,9),(6,13),(7,9),(7,10),(8,9),(8,11),(11,12),(11,13),(12,13)]; let x : List Int := [1,2,-2,2,-2,1,-1,2,1,1,-3,-3,-2,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,1,2,3,7,8,9]; let right : List Nat := [1,2,3,4,5,9,11]; let sizeOK := fun (s : List Nat) => s.length = 7 ∧ s.Nodup ∧ s.all (fun v => v < 14) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 3 = (623 : Int) ∧ bh 4 = (967 : Int) ∧ bh 3 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 18 ∧ boundary right = 19 ∧ boundary left < boundary right := by
  decide +kernel
