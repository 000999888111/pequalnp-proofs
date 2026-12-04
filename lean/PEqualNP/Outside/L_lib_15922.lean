import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_15922 :
  let edges : List (Nat × Nat) := [(0,2),(0,8),(1,6),(2,5),(2,6),(3,5),(4,5),(4,7),(4,8),(4,10),(5,6),(5,10),(6,7),(6,9),(6,10),(6,12),(7,8),(7,9),(7,10),(7,12),(8,9),(8,11)]; let x : List Int := [1,0,-3,-3,1,1,-1,1,-3,3,-1,3,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [1,6,7,8,9,12]; let right : List Nat := [0,1,2,3,4,8]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 13) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 3 = (853 : Int) ∧ bh 4 = (1343 : Int) ∧ bh 3 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 8 ∧ boundary right = 10 ∧ boundary left < boundary right := by
  decide +kernel
