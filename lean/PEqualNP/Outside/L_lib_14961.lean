import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_14961 :
  let edges : List (Nat × Nat) := [(0,3),(0,4),(0,6),(0,7),(0,8),(0,9),(0,10),(1,2),(1,3),(1,4),(1,5),(1,8),(1,9),(2,3),(2,4),(2,6),(2,7),(3,5),(3,6),(3,7),(3,8),(3,10),(4,5),(4,6),(4,7),(4,8),(4,10),(5,7),(5,8),(5,9),(6,7),(6,8),(7,8),(7,9),(7,10),(8,10),(9,10)]; let x : List Int := [2,-1,0,1,-2,-1,1,1,-2,-2,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [4,6,7,8,10]; let right : List Nat := [1,4,7,8,10]; let sizeOK := fun (s : List Nat) => s.length = 5 ∧ s.Nodup ∧ s.all (fun v => v < 11) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (215 : Int) ∧ bh 3 = (323 : Int) ∧ bh 2 < bh 3 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 19 ∧ boundary right = 21 ∧ boundary left < boundary right := by
  decide +kernel
