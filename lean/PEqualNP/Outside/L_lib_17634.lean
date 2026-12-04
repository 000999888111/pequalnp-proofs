import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_17634 : (let edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,4),(0,6),(0,7),(0,8),(0,10),(1,2),(1,6),(1,9),(2,3),(2,6),(2,7),(2,8),(2,9),(3,4),(3,6),(3,7),(3,9),(4,6),(4,10),(5,8),(5,10),(6,10),(7,8),(7,10),(8,9)]; let x : List Int := [3,-3,0,3,1,-3,2,-2,-2,0,-3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [4,5,8,9,10]; let right : List Nat := [2,3,6,7,10]; let sizeOK := fun (s : List Nat) => s.length = 5 ∧ s.Nodup ∧ s.all (fun v => v < 11) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (455 : Int) ∧ bh 4 = (1139 : Int) ∧ bh 2 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 12 ∧ boundary right = 15 ∧ boundary left < boundary right) := by
  decide +kernel
