import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_16209 :
  let edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,10),(0,11),(0,12),(0,13),(1,3),(1,5),(1,6),(1,8),(1,9),(1,10),(1,12),(1,13),(2,3),(2,5),(2,6),(2,9),(2,12),(3,5),(3,6),(3,7),(3,9),(3,10),(3,11),(3,12),(4,5),(4,6),(4,7),(4,13),(5,6),(5,9),(5,11),(5,13),(6,7),(6,11),(6,12),(7,8),(7,9),(7,11),(7,12),(8,9),(8,10),(8,12),(8,13),(9,10),(9,11),(9,12),(9,13),(10,11),(10,13),(11,12),(11,13),(12,13)]; let x : List Int := [0,0,-1,-3,-2,-3,2,-2,3,-2,1,-3,3,-3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,1,7,8,10,11,13]; let right : List Nat := [3,5,6,9,10,12,13]; let sizeOK := fun (s : List Nat) => s.length = 7 ∧ s.Nodup ∧ s.all (fun v => v < 14) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 3 = (1036 : Int) ∧ bh 4 = (1490 : Int) ∧ bh 3 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 28 ∧ boundary right = 35 ∧ boundary left < boundary right := by
  decide +kernel
