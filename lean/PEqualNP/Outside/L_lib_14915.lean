import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem PEqualNP.Outside.L_lib_14915 : (let edges : List (Nat × Nat) := [(0,1),(0,4),(0,5),(0,6),(0,12),(0,13),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,12),(1,13),(2,3),(2,5),(2,6),(2,8),(2,12),(2,13),(3,4),(3,5),(3,7),(3,8),(3,11),(4,5),(4,6),(4,8),(4,10),(4,11),(4,12),(4,13),(5,7),(5,8),(5,9),(5,13),(6,7),(6,9),(6,12),(6,13),(7,9),(7,10),(8,9),(8,12),(8,13),(9,10),(9,11),(9,12),(11,13)]; let x : List Int := [0,-2,2,-3,0,3,2,-1,2,2,-3,-2,0,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,1,3,5,7,11,12]; let right : List Nat := [0,3,4,6,8,10,11]; let sizeOK := fun (s : List Nat) => s.length = 7 ∧ s.Nodup ∧ s.all (fun v => v < 14) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 3 = (905 : Int) ∧ bh 4 = (1321 : Int) ∧ bh 3 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 27 ∧ boundary right = 28 ∧ boundary left < boundary right) := by
  first
  | decide +kernel
  | (dsimp only; decide +kernel)
  | decide
  | (dsimp only; decide)
  | rfl
