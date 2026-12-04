import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem PEqualNP.Outside.L_lib_16139 : (let edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,4),(0,8),(1,4),(1,5),(2,4),(2,11),(3,5),(3,6),(3,8),(3,11),(4,6),(4,8),(4,9),(4,11),(5,11),(6,7),(6,11),(7,8),(8,10),(9,10)]; let x : List Int := [2,2,2,-2,1,2,-1,2,-1,-1,0,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,3,6,7,10,11]; let right : List Nat := [2,3,4,6,8,10]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 12) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 3 = (324 : Int) ∧ bh 4 = (530 : Int) ∧ bh 3 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 13 ∧ boundary right = 14 ∧ boundary left < boundary right) := by
  first
  | decide +kernel
  | (dsimp only; decide +kernel)
  | decide
  | (dsimp only; decide)
  | rfl
