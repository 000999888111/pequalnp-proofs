import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem PEqualNP.Outside.L_lib_16131 : (let edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,10),(0,11),(1,2),(1,3),(1,4),(1,5),(1,8),(1,12),(2,5),(2,10),(2,12),(3,6),(3,7),(3,8),(3,9),(3,10),(3,11),(3,12),(4,5),(4,6),(4,7),(4,10),(4,11),(4,12),(5,7),(5,8),(5,9),(5,10),(5,11),(6,7),(6,8),(6,10),(6,12),(7,8),(7,9),(7,10),(7,12),(8,9),(8,11),(9,10),(10,12)]; let x : List Int := [-2,2,-1,-3,2,3,-3,-2,0,3,-2,0,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [1,2,7,8,9,12]; let right : List Nat := [1,5,7,9,11,12]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 13) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (740 : Int) ∧ bh 3 = (1092 : Int) ∧ bh 2 < bh 3 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 23 ∧ boundary right = 27 ∧ boundary left < boundary right) := by
  first
  | decide +kernel
  | (dsimp only; decide +kernel)
  | decide
  | (dsimp only; decide)
  | rfl
