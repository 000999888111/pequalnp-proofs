import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem PEqualNP.Outside.L_lib_14919 : (let edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(0,8),(0,10),(1,7),(1,8),(1,11),(1,12),(2,3),(2,6),(2,7),(2,8),(2,9),(2,10),(3,5),(3,7),(3,8),(3,9),(3,12),(4,8),(4,10),(4,11),(5,6),(5,8),(5,9),(5,10),(6,7),(6,8),(6,9),(6,10),(6,11),(6,12),(7,8),(7,9),(7,10),(7,11),(8,9),(8,10),(8,12),(9,10),(9,12),(10,12),(11,12)]; let x : List Int := [1,-3,0,2,3,2,0,0,3,0,0,1,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,1,2,3,11,12]; let right : List Nat := [0,3,4,8,9,10]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 13) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (283 : Int) ∧ bh 3 = (436 : Int) ∧ bh 2 < bh 3 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 23 ∧ boundary right = 26 ∧ boundary left < boundary right) := by
  first
  | decide +kernel
  | (dsimp only; decide +kernel)
  | decide
  | (dsimp only; decide)
  | rfl
