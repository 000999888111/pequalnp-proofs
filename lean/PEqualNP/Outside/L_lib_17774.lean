import PEqualNP.Defs

set_option synthInstance.maxSize 200000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_lib_17774 :
  let edges : List (Nat × Nat) := [(0,1),(0,2),(0,4),(0,5),(0,8),(0,11),(0,12),(1,2),(1,3),(1,4),(1,6),(1,8),(1,9),(2,8),(2,10),(3,6),(3,8),(3,9),(4,5),(4,9),(5,7),(5,10),(5,12),(6,10),(6,12),(7,9),(7,12),(8,12),(10,11),(11,12)]; let x : List Int := [-1,2,-3,1,3,3,-3,1,-1,-1,3,1,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [2,3,5,6,8,10]; let right : List Nat := [0,1,4,5,7,11]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 13) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 3 = (761 : Int) ∧ bh 4 = (1172 : Int) ∧ bh 3 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 14 ∧ boundary right = 15 ∧ boundary left < boundary right := by
  decide +kernel
