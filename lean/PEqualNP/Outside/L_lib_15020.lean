import PEqualNP.Defs

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_15020 : let edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,5),(1,3),(1,8),(1,9),(2,12),(3,4),(3,6),(3,7),(3,10),(4,7),(4,11),(5,6),(5,8),(5,9),(5,12),(6,7),(6,9),(6,12),(7,12),(8,10),(8,11),(8,12),(9,12)]; let x : List Int := [-3,-2,-1,-3,0,2,0,-3,1,-3,-1,3,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,1,2,3,10,11]; let right : List Nat := [3,5,6,8,9,11]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 13) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (333 : Int) ∧ bh 4 = (957 : Int) ∧ bh 2 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 10 ∧ boundary right = 15 ∧ boundary left < boundary right := by
  decide +kernel
