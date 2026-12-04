import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem PEqualNP.Outside.L_lib_14889 : (let edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(0,8),(0,9),(0,11),(1,2),(1,6),(1,7),(1,8),(1,9),(1,12),(1,13),(2,3),(2,4),(2,6),(2,9),(2,10),(2,12),(2,13),(3,7),(3,10),(3,11),(3,12),(4,5),(4,6),(4,7),(4,10),(5,6),(5,8),(5,13),(6,7),(6,9),(6,10),(6,13),(7,8),(7,10),(7,11),(7,12),(8,9),(8,10),(8,12),(8,13),(9,10),(9,12),(10,11),(11,13)]; let x : List Int := [-3,-3,-3,-1,1,-1,-3,-2,-3,-1,0,2,2,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,3,4,5,10,11,13]; let right : List Nat := [3,5,6,7,9,11,13]; let sizeOK := fun (s : List Nat) => s.length = 7 ∧ s.Nodup ∧ s.all (fun v => v < 14) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (314 : Int) ∧ bh 3 = (440 : Int) ∧ bh 2 < bh 3 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 24 ∧ boundary right = 29 ∧ boundary left < boundary right) := by
  first
  | decide +kernel
  | (dsimp only; decide +kernel)
  | decide
  | (dsimp only; decide)
  | rfl
