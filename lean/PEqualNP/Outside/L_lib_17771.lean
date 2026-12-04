import PEqualNP.Defs

set_option synthInstance.maxSize 200000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_lib_17771 :
  let edges : List (Nat × Nat) := [(0,2),(0,4),(0,7),(0,8),(0,10),(1,4),(1,8),(1,10),(2,3),(2,5),(2,7),(2,9),(2,10),(2,11),(3,7),(4,6),(4,9),(4,12),(5,6),(5,8),(5,10),(6,10),(7,13),(8,9),(8,10),(9,11),(9,13),(10,12),(11,12)]; let x : List Int := [3,-2,3,0,1,3,1,-1,0,-3,0,2,-1,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [2,6,7,9,10,12,13]; let right : List Nat := [1,2,4,8,11,12,13]; let sizeOK := fun (s : List Nat) => s.length = 7 ∧ s.Nodup ∧ s.all (fun v => v < 14) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (457 : Int) ∧ bh 3 = (762 : Int) ∧ bh 2 < bh 3 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 17 ∧ boundary right = 18 ∧ boundary left < boundary right := by
  decide +kernel
