import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_16141 :
  let edges : List (Nat × Nat) := [(0,4),(0,5),(0,8),(0,11),(0,12),(0,13),(1,5),(1,6),(1,8),(1,9),(1,10),(1,11),(1,13),(2,3),(2,8),(2,9),(2,11),(2,12),(2,13),(3,9),(3,10),(3,11),(3,13),(4,7),(4,8),(4,9),(4,10),(4,11),(4,13),(5,6),(5,10),(5,11),(5,12),(6,7),(6,10),(6,11),(6,13),(7,9),(7,10),(7,12),(7,13),(8,9),(8,10),(8,11),(8,13),(9,10),(9,13),(10,11),(10,12),(11,13)]; let x : List Int := [3,-2,0,1,2,0,2,1,1,1,-1,-3,2,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [1,3,4,8,9,10,11]; let right : List Nat := [0,1,2,4,8,12,13]; let sizeOK := fun (s : List Nat) => s.length = 7 ∧ s.Nodup ∧ s.all (fun v => v < 14) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 3 = (629 : Int) ∧ bh 4 = (914 : Int) ∧ bh 3 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 23 ∧ boundary right = 25 ∧ boundary left < boundary right := by
  decide +kernel
