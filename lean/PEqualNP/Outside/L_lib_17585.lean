import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_17585 : (let edges : List (Nat × Nat) := [(0,1),(0,2),(0,4),(0,12),(0,13),(1,3),(1,5),(1,10),(1,12),(2,8),(2,9),(2,12),(3,4),(3,6),(3,13),(4,7),(5,7),(5,8),(5,9),(5,13),(6,8),(6,9),(6,10),(6,11),(6,13),(7,8),(7,9),(8,11),(8,13),(9,12),(10,11),(10,12),(12,13)]; let x : List Int := [-1,1,1,3,0,2,0,-2,0,2,-2,1,2,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,1,3,5,6,7,8]; let right : List Nat := [1,4,5,8,9,10,12]; let sizeOK := fun (s : List Nat) => s.length = 7 ∧ s.Nodup ∧ s.all (fun v => v < 14) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (237 : Int) ∧ bh 4 = (625 : Int) ∧ bh 2 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 19 ∧ boundary right = 20 ∧ boundary left < boundary right) := by
  decide +kernel
