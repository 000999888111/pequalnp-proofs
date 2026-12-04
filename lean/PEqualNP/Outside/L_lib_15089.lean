import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_15089 :
  let edges : List (Nat × Nat) := [(0,2),(0,3),(0,8),(0,12),(1,2),(1,3),(1,6),(1,8),(1,11),(1,12),(2,3),(2,11),(3,4),(3,5),(3,6),(3,10),(3,11),(3,12),(3,13),(4,7),(4,8),(4,9),(4,13),(5,6),(5,8),(5,13),(6,7),(6,10),(6,11),(6,13),(7,8),(7,9),(8,9),(8,11),(9,11),(9,12),(9,13),(10,11),(10,12),(11,12),(11,13),(12,13)]; let x : List Int := [-2,0,-2,-1,-3,-1,-1,0,-1,-2,2,2,-3,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [2,3,5,6,7,10,12]; let right : List Nat := [0,2,4,5,6,9,13]; let sizeOK := fun (s : List Nat) => s.length = 7 ∧ s.Nodup ∧ s.all (fun v => v < 14) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (348 : Int) ∧ bh 4 = (832 : Int) ∧ bh 2 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 22 ∧ boundary right = 23 ∧ boundary left < boundary right := by
  decide +kernel
