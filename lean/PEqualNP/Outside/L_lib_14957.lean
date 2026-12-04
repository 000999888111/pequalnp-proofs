import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem PEqualNP.Outside.L_lib_14957 : (let edges : List (Nat × Nat) := [(0,1),(0,3),(0,4),(0,7),(0,8),(0,9),(0,11),(0,12),(0,13),(1,3),(1,5),(1,7),(1,9),(1,10),(1,13),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,10),(2,11),(2,12),(2,13),(3,4),(3,5),(3,7),(3,8),(3,9),(3,10),(3,11),(3,12),(3,13),(4,5),(4,6),(4,8),(4,9),(4,10),(4,11),(4,12),(4,13),(5,6),(5,7),(5,9),(5,10),(5,11),(5,12),(6,9),(6,10),(6,12),(7,8),(7,9),(7,10),(7,11),(7,12),(8,9),(8,10),(8,11),(9,12),(9,13),(10,11),(10,12),(10,13),(11,13),(12,13)]; let x : List Int := [1,1,-2,1,-3,0,-3,2,1,-2,1,-1,-3,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [2,3,4,7,8,9,11]; let right : List Nat := [1,2,4,8,9,11,12]; let sizeOK := fun (s : List Nat) => s.length = 7 ∧ s.Nodup ∧ s.all (fun v => v < 14) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 3 = (595 : Int) ∧ bh 4 = (854 : Int) ∧ bh 3 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 34 ∧ boundary right = 41 ∧ boundary left < boundary right) := by
  first
  | decide +kernel
  | (dsimp only; decide +kernel)
  | decide
  | (dsimp only; decide)
  | rfl
