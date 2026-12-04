import PEqualNP.Defs

set_option synthInstance.maxSize 200000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_lib_17687 :
  let edges : List (Nat × Nat) := [(0,2),(0,3),(0,4),(0,5),(0,8),(0,9),(0,11),(0,12),(1,2),(1,4),(1,5),(1,7),(1,8),(1,10),(2,3),(2,7),(2,9),(2,10),(3,5),(3,6),(3,7),(3,10),(3,11),(3,12),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(4,11),(4,12),(4,13),(5,7),(5,8),(5,9),(5,10),(5,12),(5,13),(6,7),(6,8),(6,10),(6,11),(6,13),(7,9),(7,10),(7,12),(8,9),(8,10),(8,12),(9,11),(9,12),(10,11),(10,12),(11,12),(12,13)]; let x : List Int := [-3,-1,-3,-2,0,0,3,-1,1,-2,3,2,1,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,4,5,6,7,8,9]; let right : List Nat := [1,2,3,4,5,12,13]; let sizeOK := fun (s : List Nat) => s.length = 7 ∧ s.Nodup ∧ s.all (fun v => v < 14) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 3 = (742 : Int) ∧ bh 4 = (1107 : Int) ∧ bh 3 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 29 ∧ boundary right = 31 ∧ boundary left < boundary right := by
  decide +kernel
