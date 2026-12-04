import PEqualNP.Defs

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_15941 : let edges : List (Nat × Nat) := [(0,1),(0,3),(0,8),(0,9),(1,2),(1,4),(1,7),(2,7),(2,10),(2,11),(3,4),(3,5),(3,7),(3,9),(3,10),(3,13),(4,6),(4,10),(4,11),(4,12),(4,13),(5,6),(5,7),(6,8),(6,9),(6,13),(7,8),(8,11),(8,13),(9,10),(9,12),(10,11)]; let x : List Int := [3,-3,2,3,1,2,3,2,2,-1,2,-1,-3,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,1,6,7,8,9,12]; let right : List Nat := [3,4,7,8,11,12,13]; let sizeOK := fun (s : List Nat) => s.length = 7 ∧ s.Nodup ∧ s.all (fun v => v < 14) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (398 : Int) ∧ bh 4 = (1106 : Int) ∧ bh 2 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 14 ∧ boundary right = 16 ∧ boundary left < boundary right := by
  decide +kernel
