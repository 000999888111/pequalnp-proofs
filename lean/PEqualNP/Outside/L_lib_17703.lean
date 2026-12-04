import PEqualNP.Defs

set_option synthInstance.maxSize 200000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_lib_17703 :
  let edges : List (Nat × Nat) := [(0,5),(0,6),(0,8),(0,9),(0,11),(1,4),(1,6),(1,9),(1,10),(1,11),(2,3),(2,4),(2,7),(2,10),(2,11),(3,4),(3,10),(3,11),(3,12),(4,5),(4,6),(4,7),(4,9),(4,10),(5,6),(5,7),(5,9),(6,8),(6,9),(6,12),(7,9),(9,12),(10,11),(11,12)]; let x : List Int := [3,-2,2,1,-1,0,-1,-3,1,-1,-3,-2,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,2,3,7,9,12]; let right : List Nat := [0,1,6,7,11,12]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 13) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (343 : Int) ∧ bh 3 = (559 : Int) ∧ bh 2 < bh 3 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 18 ∧ boundary right = 19 ∧ boundary left < boundary right := by
  decide +kernel
