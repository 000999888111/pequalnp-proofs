import PEqualNP.Defs

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_14806 : let edges : List (Nat × Nat) := [(0,1),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(1,2),(1,3),(1,5),(1,6),(1,7),(2,4),(2,5),(2,8),(2,10),(3,4),(3,6),(3,7),(3,8),(3,9),(3,10),(4,6),(4,7),(4,8),(5,8),(5,9),(5,10),(6,7),(6,9),(6,10),(7,8),(7,9),(8,10),(9,10)]; let x : List Int := [-3,3,-2,-2,-3,-1,1,3,3,0,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,1,2,5,9]; let right : List Nat := [2,3,5,7,9]; let sizeOK := fun (s : List Nat) => s.length = 5 ∧ s.Nodup ∧ s.all (fun v => v < 11) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 3 = (1068 : Int) ∧ bh 4 = (1551 : Int) ∧ bh 3 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 17 ∧ boundary right = 21 ∧ boundary left < boundary right := by
  decide +kernel
