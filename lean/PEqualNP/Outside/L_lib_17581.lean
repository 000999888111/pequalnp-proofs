import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_17581 : (let edges : List (Nat × Nat) := [(0,5),(0,7),(0,8),(0,9),(0,12),(0,13),(1,3),(1,4),(1,5),(1,6),(1,7),(1,9),(1,10),(1,12),(2,3),(2,4),(2,5),(2,10),(2,11),(2,12),(3,4),(3,5),(3,6),(3,7),(3,8),(3,12),(4,5),(4,6),(4,9),(4,10),(4,13),(5,6),(5,7),(5,9),(5,11),(5,12),(5,13),(6,8),(6,11),(6,13),(7,10),(7,11),(7,12),(7,13),(8,9),(8,10),(8,11),(8,12),(9,10),(9,11),(9,13),(10,11),(11,12)]; let x : List Int := [2,-2,2,-3,3,0,-3,0,-3,3,0,-2,2,-3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,1,2,6,7,8,10]; let right : List Nat := [3,5,9,10,11,12,13]; let sizeOK := fun (s : List Nat) => s.length = 7 ∧ s.Nodup ∧ s.all (fun v => v < 14) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 3 = (1228 : Int) ∧ bh 4 = (1778 : Int) ∧ bh 3 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 31 ∧ boundary right = 34 ∧ boundary left < boundary right) := by
  decide +kernel
