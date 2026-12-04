import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem PEqualNP.Outside.L_lib_14925 : (let edges : List (Nat × Nat) := [(0,6),(1,2),(1,7),(1,11),(2,6),(2,7),(2,8),(2,10),(2,12),(3,5),(3,9),(3,10),(3,11),(3,12),(4,6),(4,8),(4,11),(5,7),(5,10),(5,11),(6,7),(6,11),(6,13),(8,11),(8,12),(9,11),(9,13),(10,13),(11,12)]; let x : List Int := [0,-1,2,-1,3,-3,-2,-2,-1,-3,3,-2,-3,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [1,3,5,8,10,11,12]; let right : List Nat := [0,1,2,3,7,10,11]; let sizeOK := fun (s : List Nat) => s.length = 7 ∧ s.Nodup ∧ s.all (fun v => v < 14) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 3 = (704 : Int) ∧ bh 4 = (1126 : Int) ∧ bh 3 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 12 ∧ boundary right = 17 ∧ boundary left < boundary right) := by
  first
  | decide +kernel
  | (dsimp only; decide +kernel)
  | decide
  | (dsimp only; decide)
  | rfl
