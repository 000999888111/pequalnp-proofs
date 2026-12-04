import PEqualNP.Defs

set_option synthInstance.maxSize 200000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_lib_17732 :
  let edges : List (Nat × Nat) := [(0,1),(0,5),(1,5),(1,8),(2,7),(2,9),(3,7),(3,10),(4,7),(5,10),(6,8)]; let x : List Int := [-1,-3,3,3,-1,3,0,1,3,2,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,5,6,9,10]; let right : List Nat := [0,4,8,9,10]; let sizeOK := fun (s : List Nat) => s.length = 5 ∧ s.Nodup ∧ s.all (fun v => v < 11) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (275 : Int) ∧ bh 3 = (558 : Int) ∧ bh 2 < bh 3 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 5 ∧ boundary right = 8 ∧ boundary left < boundary right := by
  decide +kernel
