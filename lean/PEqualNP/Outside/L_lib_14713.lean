import PEqualNP.Defs

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_14713 : let edges : List (Nat × Nat) := [(0,2),(0,6),(0,7),(0,8),(0,9),(0,11),(1,4),(1,11),(2,3),(2,4),(2,6),(2,9),(2,10),(3,5),(3,9),(3,12),(4,8),(4,9),(4,11),(5,6),(5,8),(5,10),(6,10),(6,11),(6,12),(7,9),(7,10),(7,12),(8,9),(10,11)]; let x : List Int := [-3,-2,-1,-3,0,-2,-3,-3,-3,0,2,-1,-3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,2,4,8,9,11]; let right : List Nat := [1,2,3,5,10,11]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 13) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 3 = (428 : Int) ∧ bh 4 = (766 : Int) ∧ bh 3 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 12 ∧ boundary right = 14 ∧ boundary left < boundary right := by
  decide +kernel
