import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem PEqualNP.Outside.L_lib_14918 : (let edges : List (Nat × Nat) := [(0,1),(0,2),(0,4),(0,5),(0,7),(0,10),(1,4),(1,6),(1,8),(1,10),(2,4),(2,5),(2,7),(2,8),(3,5),(3,6),(3,7),(3,9),(4,6),(4,7),(4,8),(4,10),(5,9),(5,10),(6,8),(6,10),(7,9),(7,10),(8,9),(8,10)]; let x : List Int := [-1,0,2,3,-2,-3,-3,-1,-1,-2,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [2,4,5,8,9]; let right : List Nat := [1,2,5,6,8]; let sizeOK := fun (s : List Nat) => s.length = 5 ∧ s.Nodup ∧ s.all (fun v => v < 11) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (612 : Int) ∧ bh 4 = (1412 : Int) ∧ bh 2 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 15 ∧ boundary right = 16 ∧ boundary left < boundary right) := by
  first
  | decide +kernel
  | (dsimp only; decide +kernel)
  | decide
  | (dsimp only; decide)
  | rfl
