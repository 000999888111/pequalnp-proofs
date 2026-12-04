import PEqualNP.Defs

set_option synthInstance.maxSize 200000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_lib_14759 :
  let edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(0,8),(0,10),(1,2),(1,4),(1,6),(1,7),(1,8),(1,9),(1,11),(2,5),(2,9),(2,10),(3,6),(3,9),(3,11),(3,12),(4,5),(4,6),(4,7),(4,9),(4,11),(4,12),(5,8),(5,9),(5,10),(6,7),(6,9),(6,11),(7,8),(7,9),(7,12),(8,10),(9,12),(10,12)]; let x : List Int := [0,-3,2,-2,3,1,1,1,1,-1,1,-3,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [4,6,7,8,10,12]; let right : List Nat := [0,1,2,4,5,7]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 13) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (420 : Int) ∧ bh 4 = (964 : Int) ∧ bh 2 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 20 ∧ boundary right = 21 ∧ boundary left < boundary right := by
  decide +kernel
