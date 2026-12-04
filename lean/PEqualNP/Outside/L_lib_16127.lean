import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem PEqualNP.Outside.L_lib_16127 : (let edges : List (Nat × Nat) := [(0,1),(0,2),(0,4),(0,5),(0,6),(0,7),(0,11),(1,2),(1,3),(1,4),(1,5),(1,8),(1,10),(1,11),(2,3),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(2,11),(3,4),(3,6),(3,9),(3,10),(4,5),(4,8),(4,9),(4,10),(4,11),(5,8),(5,10),(5,11),(6,7),(6,10),(6,11),(7,9),(7,11),(8,9),(8,10),(9,10)]; let x : List Int := [-1,3,0,-3,3,1,2,2,-3,-1,3,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,1,4,6,8,10]; let right : List Nat := [1,2,4,7,8,11]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 12) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (636 : Int) ∧ bh 4 = (1396 : Int) ∧ bh 2 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 23 ∧ boundary right = 24 ∧ boundary left < boundary right) := by
  first
  | decide +kernel
  | (dsimp only; decide +kernel)
  | decide
  | (dsimp only; decide)
  | rfl
