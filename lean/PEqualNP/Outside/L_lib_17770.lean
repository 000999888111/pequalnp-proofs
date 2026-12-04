import PEqualNP.Defs

set_option synthInstance.maxSize 200000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_lib_17770 :
  let edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(1,2),(1,3),(1,4),(1,5),(1,6),(1,8),(1,10),(1,12),(2,4),(2,5),(2,6),(2,7),(2,8),(2,12),(3,8),(3,10),(3,13),(4,6),(4,9),(4,10),(4,11),(4,13),(5,8),(5,9),(5,10),(5,11),(5,12),(5,13),(6,8),(6,12),(6,13),(7,8),(7,9),(7,13),(8,9),(8,10),(8,11),(8,13),(9,10),(9,11),(9,12),(9,13),(10,13),(11,12),(11,13),(12,13)]; let x : List Int := [0,3,-2,2,1,3,0,-3,1,-1,-2,0,-1,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,3,4,6,7,9,11]; let right : List Nat := [0,1,2,5,6,7,13]; let sizeOK := fun (s : List Nat) => s.length = 7 ∧ s.Nodup ∧ s.all (fun v => v < 14) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 3 = (738 : Int) ∧ bh 4 = (1066 : Int) ∧ bh 3 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 29 ∧ boundary right = 30 ∧ boundary left < boundary right := by
  decide +kernel
