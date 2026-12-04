import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem PEqualNP.Outside.L_lib_14913 : (let edges : List (Nat × Nat) := [(0,3),(0,5),(0,6),(0,9),(1,4),(1,7),(1,10),(1,11),(2,11),(3,6),(3,7),(3,8),(3,9),(3,11),(4,5),(4,7),(4,11),(5,7),(5,8),(5,10),(6,7),(6,8),(7,10),(8,9),(8,11),(9,10)]; let x : List Int := [-2,3,3,-3,-1,1,-3,0,0,2,2,-3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,1,2,8,10,11]; let right : List Nat := [0,2,3,4,10,11]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 12) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (370 : Int) ∧ bh 4 = (1034 : Int) ∧ bh 2 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 15 ∧ boundary right = 16 ∧ boundary left < boundary right) := by
  first
  | decide +kernel
  | (dsimp only; decide +kernel)
  | decide
  | (dsimp only; decide)
  | rfl
