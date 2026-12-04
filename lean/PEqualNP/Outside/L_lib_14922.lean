import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem PEqualNP.Outside.L_lib_14922 : (let edges : List (Nat × Nat) := [(0,6),(0,10),(1,2),(1,4),(1,5),(1,9),(2,3),(2,6),(2,10),(2,12),(3,5),(3,7),(3,8),(3,9),(3,10),(4,8),(4,9),(4,11),(5,7),(5,8),(5,10),(6,7),(6,10),(6,12),(7,8),(7,12),(9,12),(10,11)]; let x : List Int := [1,-3,3,-2,1,-2,-2,-1,-2,3,-1,-1,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,4,6,9,10,11]; let right : List Nat := [2,3,4,5,6,8]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 13) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 3 = (702 : Int) ∧ bh 4 = (1075 : Int) ∧ bh 3 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 11 ∧ boundary right = 17 ∧ boundary left < boundary right) := by
  first
  | decide +kernel
  | (dsimp only; decide +kernel)
  | decide
  | (dsimp only; decide)
  | rfl
