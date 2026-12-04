import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_17758 :
  let edges : List (Nat × Nat) := [(0,1),(0,3),(0,6),(0,10),(0,11),(0,12),(1,3),(1,8),(1,9),(1,10),(2,4),(2,9),(2,11),(3,4),(3,5),(3,12),(4,6),(4,9),(4,12),(4,13),(5,6),(5,9),(6,7),(6,11),(6,13),(7,8),(8,11),(8,12),(8,13),(9,11),(10,11)]; let x : List Int := [3,3,2,2,0,2,0,1,1,-3,0,0,2,-3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,3,4,5,7,9,12]; let right : List Nat := [2,3,5,6,9,12,13]; let sizeOK := fun (s : List Nat) => s.length = 7 ∧ s.Nodup ∧ s.all (fun v => v < 14) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (332 : Int) ∧ bh 4 = (912 : Int) ∧ bh 2 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 15 ∧ boundary right = 17 ∧ boundary left < boundary right := by
  decide +kernel
