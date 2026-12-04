import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_17778 : (let edges : List (Nat × Nat) := [(0,2),(0,8),(0,11),(1,2),(1,6),(1,8),(1,10),(2,8),(2,9),(3,5),(3,6),(3,9),(3,10),(4,5),(4,6),(4,7),(4,9),(4,10),(5,6),(5,8),(5,9),(6,7),(6,8),(6,10),(7,9),(7,10)]; let x : List Int := [2,2,2,-2,-1,-3,-1,-3,-2,-3,2,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,2,4,6,7,11]; let right : List Nat := [0,1,3,6,8,9]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 12) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (273 : Int) ∧ bh 3 = (479 : Int) ∧ bh 2 < bh 3 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 14 ∧ boundary right = 16 ∧ boundary left < boundary right) := by
  decide +kernel
