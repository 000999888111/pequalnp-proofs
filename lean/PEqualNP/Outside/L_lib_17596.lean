import PEqualNP.Defs

set_option synthInstance.maxSize 200000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_lib_17596 :
  let edges : List (Nat × Nat) := [(0,7),(0,12),(1,3),(1,4),(1,8),(1,11),(2,3),(2,4),(2,5),(2,9),(2,13),(3,4),(3,6),(3,13),(4,5),(4,10),(4,13),(5,9),(6,8),(6,10),(6,11),(9,12),(9,13),(10,12),(10,13),(11,12),(11,13)]; let x : List Int := [2,3,-1,2,1,-2,2,2,1,-1,2,2,0,-3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [2,5,7,8,9,10,12]; let right : List Nat := [1,3,5,7,8,10,11]; let sizeOK := fun (s : List Nat) => s.length = 7 ∧ s.Nodup ∧ s.all (fun v => v < 14) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (249 : Int) ∧ bh 4 = (749 : Int) ∧ bh 2 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 13 ∧ boundary right = 17 ∧ boundary left < boundary right := by
  decide +kernel
