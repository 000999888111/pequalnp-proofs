import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_15027 :
  let edges : List (Nat × Nat) := [(0,5),(0,9),(0,10),(1,2),(1,6),(1,10),(2,3),(2,4),(2,7),(2,9),(2,10),(3,4),(3,5),(3,6),(3,7),(3,9),(3,11),(5,7),(5,9),(5,10),(5,11),(6,7),(6,9),(7,9),(8,11),(9,10)]; let x : List Int := [-1,3,2,0,0,-2,-2,0,3,3,-1,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,3,4,5,9,10]; let right : List Nat := [0,2,3,6,7,8]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 12) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (352 : Int) ∧ bh 4 = (908 : Int) ∧ bh 2 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 12 ∧ boundary right = 16 ∧ boundary left < boundary right := by
  decide +kernel
