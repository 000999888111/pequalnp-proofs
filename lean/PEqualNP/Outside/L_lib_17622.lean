import PEqualNP.Defs

set_option synthInstance.maxSize 200000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_lib_17622 :
  let edges : List (Nat × Nat) := [(0,1),(0,6),(0,8),(0,10),(0,11),(0,13),(1,2),(1,3),(1,4),(1,7),(1,8),(1,9),(1,11),(1,12),(2,4),(2,7),(2,8),(2,10),(2,11),(3,4),(3,7),(3,8),(3,9),(3,12),(4,5),(4,8),(4,9),(4,12),(4,13),(5,6),(5,9),(5,11),(5,12),(6,7),(6,11),(6,12),(6,13),(7,10),(7,13),(9,11),(9,12),(9,13),(10,12),(11,12),(12,13)]; let x : List Int := [-2,3,0,3,0,-2,-2,-2,1,-1,0,0,-2,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [2,3,4,5,6,7,13]; let right : List Nat := [0,2,3,5,7,9,13]; let sizeOK := fun (s : List Nat) => s.length = 7 ∧ s.Nodup ∧ s.all (fun v => v < 14) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 3 = (877 : Int) ∧ bh 4 = (1272 : Int) ∧ bh 3 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 23 ∧ boundary right = 28 ∧ boundary left < boundary right := by
  decide +kernel
