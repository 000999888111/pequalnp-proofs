import PEqualNP.Defs

set_option synthInstance.maxSize 200000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_lib_17728 :
  let edges : List (Nat × Nat) := [(0,2),(0,3),(0,4),(0,6),(1,2),(1,4),(1,6),(1,8),(1,13),(2,7),(2,11),(2,12),(3,6),(3,8),(3,9),(3,10),(3,11),(3,13),(4,6),(4,7),(4,10),(4,11),(5,6),(5,10),(5,11),(5,12),(6,10),(6,11),(6,12),(6,13),(7,8),(8,9),(8,12),(9,10),(9,11),(10,11),(10,13)]; let x : List Int := [-1,2,2,-2,-1,-3,-3,2,-1,-3,3,-3,3,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,1,3,4,6,8,12]; let right : List Nat := [0,3,4,5,7,9,11]; let sizeOK := fun (s : List Nat) => s.length = 7 ∧ s.Nodup ∧ s.all (fun v => v < 14) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (648 : Int) ∧ bh 4 = (1548 : Int) ∧ bh 2 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 18 ∧ boundary right = 19 ∧ boundary left < boundary right := by
  decide +kernel
