import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_14947 :
  let edges : List (Nat × Nat) := [(0,2),(0,3),(0,6),(0,8),(0,9),(0,11),(0,12),(0,13),(1,3),(1,4),(1,6),(1,7),(1,8),(1,10),(1,13),(2,3),(2,8),(2,9),(2,11),(2,12),(2,13),(3,11),(3,13),(4,6),(4,7),(5,7),(5,11),(5,13),(6,11),(6,12),(7,8),(7,9),(7,11),(7,12),(8,9),(8,11),(9,11),(9,12),(9,13),(10,11),(10,12),(10,13)]; let x : List Int := [3,1,-3,0,2,1,3,3,-2,0,1,1,1,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,1,3,4,7,8,12]; let right : List Nat := [0,3,6,7,9,12,13]; let sizeOK := fun (s : List Nat) => s.length = 7 ∧ s.Nodup ∧ s.all (fun v => v < 14) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 3 = (523 : Int) ∧ bh 4 = (809 : Int) ∧ bh 3 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 22 ∧ boundary right = 23 ∧ boundary left < boundary right := by
  decide +kernel
