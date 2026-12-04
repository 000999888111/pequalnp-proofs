import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem PEqualNP.Outside.L_lib_14887 : (let edges : List (Nat × Nat) := [(0,1),(0,2),(0,5),(0,6),(0,8),(1,2),(1,7),(1,10),(2,6),(2,7),(2,9),(3,4),(3,6),(3,7),(3,8),(4,5),(4,6),(4,7),(5,6),(5,7),(5,8),(5,9),(6,8),(6,9),(6,10),(7,8),(7,10),(8,10),(9,10)]; let x : List Int := [2,-2,0,-3,3,3,2,1,-2,0,-3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,4,5,6,9]; let right : List Nat := [0,5,7,8,10]; let sizeOK := fun (s : List Nat) => s.length = 5 ∧ s.Nodup ∧ s.all (fun v => v < 11) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 3 = (658 : Int) ∧ bh 4 = (1017 : Int) ∧ bh 3 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 13 ∧ boundary right = 15 ∧ boundary left < boundary right) := by
  first
  | decide +kernel
  | (dsimp only; decide +kernel)
  | decide
  | (dsimp only; decide)
  | rfl
