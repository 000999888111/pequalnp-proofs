import PEqualNP.Defs

set_option synthInstance.maxSize 200000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_lib_17769 :
  let edges : List (Nat × Nat) := [(0,1),(0,2),(0,6),(0,8),(1,3),(1,6),(1,8),(1,11),(2,7),(2,9),(3,4),(3,6),(3,11),(4,6),(4,11),(5,6),(5,7),(6,7),(6,8),(6,9),(7,10),(9,12)]; let x : List Int := [-3,-3,-2,-3,0,-2,3,-2,-3,3,-2,0,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,1,2,6,7,8]; let right : List Nat := [0,1,3,5,7,10]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 13) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 3 = (789 : Int) ∧ bh 4 = (1277 : Int) ∧ bh 3 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 9 ∧ boundary right = 12 ∧ boundary left < boundary right := by
  decide +kernel
