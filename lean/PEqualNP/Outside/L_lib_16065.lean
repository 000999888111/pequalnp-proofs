import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_16065 :
  let edges : List (Nat × Nat) := [(0,1),(0,2),(0,4),(0,5),(0,7),(0,9),(0,10),(1,2),(1,4),(1,5),(1,6),(1,8),(1,9),(1,10),(1,11),(1,12),(2,3),(2,4),(2,6),(2,7),(2,8),(2,10),(2,11),(2,12),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(3,11),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(4,11),(4,12),(5,6),(5,7),(5,8),(5,9),(5,12),(6,7),(6,8),(6,9),(6,11),(6,12),(7,9),(7,10),(7,11),(8,9),(8,10),(8,11),(8,12),(9,10),(10,11),(10,12)]; let x : List Int := [2,-1,2,-1,-1,-3,1,2,-1,3,-1,-2,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,1,3,4,8,11]; let right : List Nat := [2,5,6,9,10,11]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 13) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (531 : Int) ∧ bh 3 = (757 : Int) ∧ bh 2 < bh 3 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 34 ∧ boundary right = 38 ∧ boundary left < boundary right := by
  decide +kernel
