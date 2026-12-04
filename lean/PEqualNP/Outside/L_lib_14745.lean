import PEqualNP.Defs

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_14745 : let edges : List (Nat × Nat) := [(0,2),(0,4),(0,5),(0,6),(0,9),(1,4),(1,5),(1,10),(2,6),(2,10),(3,4),(5,7),(5,8),(5,12),(6,10),(6,12),(7,8),(7,10),(7,11),(10,11)]; let x : List Int := [3,-3,-2,0,-3,3,2,2,-3,1,-2,0,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [3,4,5,8,10,12]; let right : List Nat := [2,3,5,9,10,11]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 13) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (430 : Int) ∧ bh 3 = (771 : Int) ∧ bh 2 < bh 3 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 12 ∧ boundary right = 13 ∧ boundary left < boundary right := by
  decide +kernel
