import PEqualNP.Defs

set_option synthInstance.maxSize 200000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_lib_17719 :
  let edges : List (Nat × Nat) := [(0,1),(0,4),(0,6),(0,7),(0,8),(0,10),(0,13),(1,4),(1,6),(1,7),(1,12),(1,13),(2,3),(2,5),(2,6),(2,8),(2,9),(2,10),(2,13),(3,4),(3,5),(3,6),(3,8),(3,13),(4,5),(4,8),(4,9),(4,10),(4,11),(4,12),(4,13),(5,7),(5,8),(5,11),(5,13),(6,8),(6,9),(6,10),(7,9),(7,11),(7,12),(7,13),(8,9),(8,11),(8,12),(9,10),(9,11),(9,12),(10,12),(10,13),(11,12),(12,13)]; let x : List Int := [1,2,1,3,3,-3,-1,2,-2,-2,3,-1,1,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [3,4,6,8,9,12,13]; let right : List Nat := [0,2,3,4,6,11,12]; let sizeOK := fun (s : List Nat) => s.length = 7 ∧ s.Nodup ∧ s.all (fun v => v < 14) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 3 = (1012 : Int) ∧ bh 4 = (1456 : Int) ∧ bh 3 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 29 ∧ boundary right = 33 ∧ boundary left < boundary right := by
  decide +kernel
