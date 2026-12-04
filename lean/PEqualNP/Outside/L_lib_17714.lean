import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_17714 : (let edges : List (Nat × Nat) := [(0,5),(0,7),(0,8),(0,9),(1,4),(1,10),(2,3),(2,4),(2,5),(2,7),(2,9),(2,10),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(4,5),(4,9),(4,10),(5,6),(5,7),(5,9),(5,10),(6,8),(6,9),(6,10),(7,8),(7,9),(8,9),(9,10)]; let x : List Int := [2,-2,0,1,-1,0,0,1,-2,1,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [3,4,6,9,10]; let right : List Nat := [1,3,5,7,9]; let sizeOK := fun (s : List Nat) => s.length = 5 ∧ s.Nodup ∧ s.all (fun v => v < 11) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 3 = (240 : Int) ∧ bh 4 = (367 : Int) ∧ bh 3 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 17 ∧ boundary right = 21 ∧ boundary left < boundary right) := by
  decide +kernel
