import PEqualNP.Defs

set_option synthInstance.maxSize 200000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_lib_17624 :
  let edges : List (Nat × Nat) := [(0,3),(0,7),(0,8),(0,9),(0,10),(0,11),(1,3),(1,5),(1,6),(1,9),(1,10),(2,4),(2,5),(2,8),(3,5),(3,6),(3,7),(3,9),(4,10),(5,11),(6,8),(7,8),(7,9),(7,10),(8,9),(9,11),(10,11)]; let x : List Int := [0,-2,-3,3,-2,3,1,1,-3,-3,-3,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,4,6,8,9,11]; let right : List Nat := [1,4,5,6,7,9]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 12) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (432 : Int) ∧ bh 3 = (725 : Int) ∧ bh 2 < bh 3 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 14 ∧ boundary right = 17 ∧ boundary left < boundary right := by
  decide +kernel
