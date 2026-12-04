import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_15959 :
  let edges : List (Nat × Nat) := [(0,1),(0,3),(0,4),(0,5),(0,6),(0,8),(1,2),(1,5),(1,6),(1,9),(1,10),(1,13),(2,4),(2,6),(2,7),(2,9),(2,11),(3,4),(3,5),(3,7),(3,9),(3,10),(3,12),(3,13),(4,5),(4,7),(4,9),(4,10),(4,13),(5,8),(5,10),(5,11),(5,13),(6,7),(6,10),(7,9),(7,12),(7,13),(9,11),(9,12),(10,11),(10,12),(11,13)]; let x : List Int := [3,2,1,-1,1,1,0,3,-1,-1,3,-2,-1,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [2,5,6,10,11,12,13]; let right : List Nat := [0,1,2,4,8,12,13]; let sizeOK := fun (s : List Nat) => s.length = 7 ∧ s.Nodup ∧ s.all (fun v => v < 14) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (378 : Int) ∧ bh 3 = (579 : Int) ∧ bh 2 < bh 3 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 23 ∧ boundary right = 25 ∧ boundary left < boundary right := by
  decide +kernel
