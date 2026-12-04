import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_14819 :
  let edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,6),(0,9),(0,10),(0,11),(1,3),(1,4),(1,8),(1,9),(1,10),(2,3),(2,4),(2,6),(2,9),(2,10),(2,11),(3,4),(3,5),(3,7),(3,8),(3,9),(3,10),(3,12),(4,5),(4,10),(4,12),(5,8),(5,9),(5,11),(6,9),(6,12),(7,8),(7,9),(7,10),(7,12),(8,9),(8,10),(8,11),(8,12),(9,12),(10,12),(11,12)]; let x : List Int := [1,-2,1,3,3,-2,-2,1,2,-3,-3,0,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,2,5,6,7,9]; let right : List Nat := [0,1,5,9,10,11]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 13) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (737 : Int) ∧ bh 3 = (1094 : Int) ∧ bh 2 < bh 3 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 21 ∧ boundary right = 24 ∧ boundary left < boundary right := by
  decide +kernel
