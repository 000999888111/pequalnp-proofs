import PEqualNP.Defs

set_option synthInstance.maxSize 200000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_lib_17702 :
  let edges : List (Nat × Nat) := [(0,3),(0,4),(0,5),(0,7),(0,8),(0,10),(1,4),(1,5),(1,7),(1,8),(2,3),(2,4),(2,5),(2,7),(2,8),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(4,5),(4,7),(4,8),(5,7),(5,8),(6,8),(6,9),(6,10)]; let x : List Int := [3,-3,3,2,-1,-1,0,2,-1,-1,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,2,3,7,10]; let right : List Nat := [1,3,4,7,8]; let sizeOK := fun (s : List Nat) => s.length = 5 ∧ s.Nodup ∧ s.all (fun v => v < 11) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 3 = (494 : Int) ∧ bh 4 = (760 : Int) ∧ bh 3 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 15 ∧ boundary right = 16 ∧ boundary left < boundary right := by
  decide +kernel
