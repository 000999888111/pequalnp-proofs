import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_17584 : (let edges : List (Nat × Nat) := [(0,2),(0,3),(0,10),(0,11),(0,12),(1,3),(1,5),(1,10),(1,12),(2,3),(2,4),(2,5),(2,6),(2,10),(3,7),(3,9),(4,5),(4,8),(4,10),(5,9),(6,11),(7,8),(7,9),(7,12),(8,11),(9,12),(10,11),(11,12)]; let x : List Int := [2,-3,-1,2,1,-1,1,2,1,0,1,2,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,2,6,9,10,11]; let right : List Nat := [1,3,4,5,10,11]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 13) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (241 : Int) ∧ bh 3 = (406 : Int) ∧ bh 2 < bh 3 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 13 ∧ boundary right = 15 ∧ boundary left < boundary right) := by
  decide +kernel
