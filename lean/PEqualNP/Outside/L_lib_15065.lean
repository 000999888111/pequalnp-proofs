import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_15065 :
  let edges : List (Nat × Nat) := [(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(1,3),(1,4),(1,5),(1,6),(1,7),(1,9),(1,10),(2,3),(2,5),(2,6),(2,7),(2,8),(3,4),(3,5),(3,6),(3,7),(3,9),(4,5),(4,6),(4,8),(4,10),(5,8),(6,7),(6,8),(7,8),(7,10),(8,9),(8,10),(9,10)]; let x : List Int := [1,3,-2,-3,3,-3,-2,-2,3,1,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,4,5,8,10]; let right : List Nat := [0,3,6,7,10]; let sizeOK := fun (s : List Nat) => s.length = 5 ∧ s.Nodup ∧ s.all (fun v => v < 11) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (648 : Int) ∧ bh 4 = (1436 : Int) ∧ bh 2 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 18 ∧ boundary right = 21 ∧ boundary left < boundary right := by
  decide +kernel
