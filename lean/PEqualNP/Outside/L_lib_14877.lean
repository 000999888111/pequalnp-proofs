import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem PEqualNP.Outside.L_lib_14877 : (let edges : List (Nat × Nat) := [(0,1),(0,5),(0,7),(0,12),(1,2),(1,5),(1,6),(1,10),(2,4),(2,12),(3,8),(3,9),(4,6),(4,9),(5,10),(6,7),(6,9),(6,10),(6,12),(7,9),(9,11)]; let x : List Int := [-2,-2,3,-1,-1,-3,3,0,-1,-2,-2,3,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [3,4,5,7,8,11]; let right : List Nat := [1,2,3,4,5,6]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 13) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (382 : Int) ∧ bh 3 = (688 : Int) ∧ bh 2 < bh 3 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 11 ∧ boundary right = 12 ∧ boundary left < boundary right) := by
  first
  | decide +kernel
  | (dsimp only; decide +kernel)
  | decide
  | (dsimp only; decide)
  | rfl
