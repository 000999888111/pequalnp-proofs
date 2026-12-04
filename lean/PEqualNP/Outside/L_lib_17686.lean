import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_17686 :
  let edges : List (Nat × Nat) := [(0,1),(0,3),(0,4),(0,6),(0,7),(0,10),(1,2),(1,4),(1,5),(1,7),(1,9),(2,3),(2,5),(2,7),(2,8),(2,9),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(4,5),(4,8),(4,9),(5,10),(6,7),(7,8),(7,9),(8,9)]; let x : List Int := [1,1,3,3,-1,-2,0,2,-2,3,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,4,7,8,10]; let right : List Nat := [0,2,3,4,6]; let sizeOK := fun (s : List Nat) => s.length = 5 ∧ s.Nodup ∧ s.all (fun v => v < 11) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (323 : Int) ∧ bh 4 = (755 : Int) ∧ bh 2 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 17 ∧ boundary right = 18 ∧ boundary left < boundary right := by
  decide +kernel
