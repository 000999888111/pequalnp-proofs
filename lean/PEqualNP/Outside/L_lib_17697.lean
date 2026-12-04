import PEqualNP.Defs

set_option synthInstance.maxSize 200000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_lib_17697 :
  let edges : List (Nat × Nat) := [(0,5),(0,7),(0,10),(0,11),(0,13),(1,2),(1,4),(1,10),(2,4),(2,6),(2,8),(2,9),(2,10),(3,4),(3,7),(3,9),(3,10),(3,11),(4,7),(4,13),(5,6),(5,8),(5,11),(5,12),(5,13),(6,8),(7,11),(7,12),(8,9),(9,11),(11,12),(12,13)]; let x : List Int := [-3,1,3,3,-1,0,-2,1,-1,0,-3,-3,-1,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,1,2,5,6,9,11]; let right : List Nat := [1,4,6,7,9,11,13]; let sizeOK := fun (s : List Nat) => s.length = 7 ∧ s.Nodup ∧ s.all (fun v => v < 14) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (597 : Int) ∧ bh 4 = (1433 : Int) ∧ bh 2 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 17 ∧ boundary right = 20 ∧ boundary left < boundary right := by
  decide +kernel
