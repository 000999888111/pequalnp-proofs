import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_15943 : (let edges : List (Nat × Nat) := [(0,11),(1,3),(1,4),(1,6),(1,7),(1,8),(1,10),(1,11),(2,3),(2,4),(2,6),(2,8),(2,10),(3,4),(3,6),(3,7),(3,9),(3,10),(3,11),(3,13),(4,11),(5,8),(5,9),(5,13),(6,11),(6,12),(7,10),(7,12),(8,9),(9,12),(9,13),(11,13)]; let x : List Int := [3,3,-1,-1,-2,-3,2,2,-3,-1,0,2,2,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [1,2,3,4,5,8,10]; let right : List Nat := [1,7,8,9,10,11,12]; let sizeOK := fun (s : List Nat) => s.length = 7 ∧ s.Nodup ∧ s.all (fun v => v < 14) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (302 : Int) ∧ bh 4 = (898 : Int) ∧ bh 2 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 14 ∧ boundary right = 17 ∧ boundary left < boundary right) := by
  decide +kernel
