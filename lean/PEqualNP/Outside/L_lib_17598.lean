import PEqualNP.Defs

set_option synthInstance.maxSize 200000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_lib_17598 :
  let edges : List (Nat × Nat) := [(0,5),(1,3),(1,6),(1,7),(2,3),(2,4),(2,5),(2,8),(2,10),(2,11),(3,6),(3,7),(3,8),(4,5),(4,6),(4,7),(4,8),(4,10),(5,7),(5,8),(5,9),(6,7),(6,10),(6,11),(7,11),(8,10),(9,10),(10,11)]; let x : List Int := [-1,0,-1,-2,0,2,-2,-1,0,2,-2,-3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [2,4,5,6,7,10]; let right : List Nat := [0,2,4,6,8,9]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 12) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (133 : Int) ∧ bh 3 = (237 : Int) ∧ bh 2 < bh 3 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 16 ∧ boundary right = 18 ∧ boundary left < boundary right := by
  decide +kernel
