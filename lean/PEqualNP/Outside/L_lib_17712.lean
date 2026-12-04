import PEqualNP.Defs

set_option synthInstance.maxSize 200000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_lib_17712 :
  let edges : List (Nat × Nat) := [(0,1),(0,2),(0,4),(0,5),(0,8),(0,10),(0,11),(0,12),(1,4),(1,5),(1,7),(1,8),(1,10),(1,12),(2,5),(2,6),(2,7),(2,8),(2,9),(2,11),(3,4),(3,5),(3,6),(3,7),(3,10),(3,11),(3,12),(4,5),(4,9),(4,10),(4,12),(5,6),(5,7),(5,8),(5,10),(6,7),(6,10),(7,10),(7,11),(7,12),(8,10),(8,12),(9,11),(10,12)]; let x : List Int := [-2,1,-2,1,-3,3,-3,-2,1,-3,-3,-3,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [2,3,6,7,8,10]; let right : List Nat := [0,1,3,7,8,9]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 13) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 3 = (790 : Int) ∧ bh 4 = (1209 : Int) ∧ bh 3 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 22 ∧ boundary right = 29 ∧ boundary left < boundary right := by
  decide +kernel
