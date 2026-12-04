import PEqualNP.Defs

set_option synthInstance.maxSize 200000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_lib_17767 :
  let edges : List (Nat × Nat) := [(0,1),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,11),(0,12),(0,13),(1,2),(1,4),(1,7),(1,8),(1,9),(1,10),(1,11),(1,12),(1,13),(2,3),(2,5),(2,7),(2,9),(2,12),(2,13),(3,4),(3,6),(3,8),(3,10),(3,11),(4,6),(4,7),(4,8),(4,10),(4,11),(4,12),(4,13),(5,6),(5,7),(5,8),(5,9),(5,10),(5,11),(6,7),(6,8),(6,9),(7,8),(7,9),(7,11),(7,13),(8,9),(9,11),(9,12),(10,12),(11,12),(11,13)]; let x : List Int := [-1,2,-2,-3,-3,0,3,0,-3,-3,-1,2,1,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [1,2,4,5,6,9,10]; let right : List Nat := [1,2,4,5,6,7,11]; let sizeOK := fun (s : List Nat) => s.length = 7 ∧ s.Nodup ∧ s.all (fun v => v < 14) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (760 : Int) ∧ bh 3 = (1102 : Int) ∧ bh 2 < bh 3 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 32 ∧ boundary right = 33 ∧ boundary left < boundary right := by
  decide +kernel
