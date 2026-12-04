import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_16002 :
  let edges : List (Nat × Nat) := [(0,4),(0,6),(0,7),(0,9),(0,11),(1,2),(1,3),(1,6),(1,11),(2,3),(2,4),(2,8),(2,12),(3,4),(3,9),(3,11),(4,10),(5,8),(5,11),(5,12),(6,9),(6,10),(7,11),(7,12),(11,12)]; let x : List Int := [-3,1,2,1,-1,3,-3,-2,-3,3,-1,-1,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,2,7,8,11,12]; let right : List Nat := [0,2,3,4,8,11]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 13) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (431 : Int) ∧ bh 3 = (748 : Int) ∧ bh 2 < bh 3 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 11 ∧ boundary right = 13 ∧ boundary left < boundary right := by
  decide +kernel
