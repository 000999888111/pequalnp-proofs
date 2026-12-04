import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_16149 :
  let edges : List (Nat × Nat) := [(0,1),(0,10),(1,2),(1,3),(1,6),(2,5),(2,6),(2,9),(2,10),(3,4),(3,5),(4,7),(4,9),(5,6),(5,8),(5,9),(7,11),(8,9),(8,10),(8,11),(9,11),(10,11)]; let x : List Int := [2,2,3,-1,2,3,-1,-2,3,0,1,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,1,4,7,8,9]; let right : List Nat := [0,3,5,7,9,11]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 12) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (289 : Int) ∧ bh 3 = (518 : Int) ∧ bh 2 < bh 3 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 12 ∧ boundary right = 13 ∧ boundary left < boundary right := by
  decide +kernel
