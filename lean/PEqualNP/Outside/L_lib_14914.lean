import PEqualNP.Defs

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_14914 : let edges : List (Nat × Nat) := [(0,1),(0,5),(0,6),(1,3),(1,5),(1,7),(2,4),(2,9),(2,10),(4,6),(4,7),(4,8),(5,7),(5,8),(5,9),(5,10),(6,10),(9,10)]; let x : List Int := [1,1,-1,2,1,2,1,2,0,1,-3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [2,4,5,6,8]; let right : List Nat := [0,1,4,5,9]; let sizeOK := fun (s : List Nat) => s.length = 5 ∧ s.Nodup ∧ s.all (fun v => v < 11) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 3 = (264 : Int) ∧ bh 4 = (437 : Int) ∧ bh 3 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 10 ∧ boundary right = 12 ∧ boundary left < boundary right := by
  decide +kernel
