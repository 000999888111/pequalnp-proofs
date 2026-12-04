import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_17604 :
  let edges : List (Nat × Nat) := [(0,1),(0,2),(0,5),(0,6),(0,9),(0,10),(0,12),(1,2),(1,4),(1,5),(1,8),(1,10),(1,11),(1,12),(2,3),(2,4),(2,5),(2,8),(2,9),(3,6),(3,7),(3,11),(3,12),(4,6),(4,7),(4,8),(4,9),(4,11),(5,10),(5,11),(5,12),(6,9),(6,12),(7,8),(7,9),(7,10),(7,12),(8,9),(8,10),(8,11),(9,10),(10,11)]; let x : List Int := [3,-3,-1,0,-1,0,2,-2,2,-1,1,0,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [1,3,5,6,11,12]; let right : List Nat := [0,2,3,7,8,10]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 13) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 3 = (665 : Int) ∧ bh 4 = (965 : Int) ∧ bh 3 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 18 ∧ boundary right = 23 ∧ boundary left < boundary right := by
  decide +kernel
