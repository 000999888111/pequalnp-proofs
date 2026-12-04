import PEqualNP.Defs

set_option synthInstance.maxSize 200000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_lib_17615 :
  let edges : List (Nat × Nat) := [(0,2),(0,3),(0,4),(0,5),(0,8),(0,10),(1,2),(1,5),(1,6),(1,9),(2,3),(2,8),(2,9),(3,7),(4,7),(4,9),(4,10),(5,6),(5,9),(6,7),(6,9),(6,10),(7,9),(7,10),(8,9)]; let x : List Int := [2,-2,-2,3,1,-1,3,1,3,0,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [5,6,8,9,10]; let right : List Nat := [0,2,4,7,9]; let sizeOK := fun (s : List Nat) => s.length = 5 ∧ s.Nodup ∧ s.all (fun v => v < 11) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (333 : Int) ∧ bh 4 = (877 : Int) ∧ bh 2 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 13 ∧ boundary right = 15 ∧ boundary left < boundary right := by
  decide +kernel
