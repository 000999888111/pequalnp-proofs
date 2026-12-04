import PEqualNP.Defs

set_option synthInstance.maxSize 200000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_lib_17628 :
  let edges : List (Nat × Nat) := [(0,1),(0,2),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(1,2),(1,3),(1,4),(1,6),(1,7),(1,8),(1,10),(1,11),(2,3),(2,4),(2,5),(2,8),(2,9),(2,11),(3,5),(3,6),(3,8),(3,10),(4,6),(4,7),(4,8),(5,6),(5,7),(5,8),(5,10),(6,7),(6,8),(6,11),(7,9),(7,10),(8,9),(8,10),(9,10),(10,11)]; let x : List Int := [2,3,-3,-3,3,0,3,3,0,-3,2,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [1,2,4,6,7,11]; let right : List Nat := [3,4,5,6,9,10]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 12) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 3 = (846 : Int) ∧ bh 4 = (1269 : Int) ∧ bh 3 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 20 ∧ boundary right = 25 ∧ boundary left < boundary right := by
  decide +kernel
