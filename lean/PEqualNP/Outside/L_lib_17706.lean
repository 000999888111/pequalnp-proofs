import PEqualNP.Defs

set_option synthInstance.maxSize 200000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_lib_17706 :
  let edges : List (Nat × Nat) := [(0,2),(0,3),(0,5),(0,6),(0,7),(0,8),(0,10),(0,11),(1,2),(1,5),(1,6),(1,7),(1,8),(1,11),(2,3),(2,5),(2,6),(2,7),(2,9),(2,11),(3,4),(3,5),(3,9),(3,11),(4,6),(4,7),(4,9),(4,10),(5,7),(5,9),(5,10),(5,11),(6,7),(6,8),(6,9),(6,11),(7,8),(7,9),(7,10),(7,11),(8,9),(9,11)]; let x : List Int := [1,0,0,-2,0,3,-2,-2,2,-2,3,-3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,2,5,7,8,11]; let right : List Nat := [0,1,4,6,7,9]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 12) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 3 = (702 : Int) ∧ bh 4 = (1032 : Int) ∧ bh 3 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 23 ∧ boundary right = 25 ∧ boundary left < boundary right := by
  decide +kernel
