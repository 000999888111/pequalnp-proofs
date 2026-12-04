import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_14975 :
  let edges : List (Nat × Nat) := [(0,1),(0,2),(0,5),(0,6),(0,7),(0,8),(0,11),(0,12),(1,4),(1,5),(1,7),(1,8),(1,9),(1,11),(1,12),(2,4),(2,5),(2,6),(2,8),(2,11),(3,5),(3,6),(3,8),(3,9),(4,6),(4,7),(4,11),(5,6),(5,7),(5,8),(5,10),(5,12),(6,8),(6,9),(7,10),(7,11),(7,12),(8,10),(8,11),(9,10),(9,11),(9,12),(10,12),(11,12)]; let x : List Int := [1,-1,3,-2,2,0,-1,-2,2,-2,-1,3,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,1,5,7,8,10]; let right : List Nat := [0,1,2,6,7,9]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 13) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (388 : Int) ∧ bh 3 = (592 : Int) ∧ bh 2 < bh 3 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 21 ∧ boundary right = 26 ∧ boundary left < boundary right := by
  decide +kernel
