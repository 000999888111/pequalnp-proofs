import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_16180 :
    let edges : List (Nat × Nat) := [(0,4),(0,9),(1,10),(2,4),(2,6),(2,7),(2,11),(3,5),(3,9),(4,5),(4,8),(4,12),(6,10),(7,11),(8,13),(9,11),(9,12),(10,11),(10,13),(12,13)]; let x : List Int := [0,-2,2,1,-1,-2,3,3,0,0,2,-3,3,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [3,4,7,8,11,12,13]; let right : List Nat := [2,3,7,8,10,12,13]; let sizeOK := fun (s : List Nat) => s.length = 7 ∧ s.Nodup ∧ s.all (fun v => v < 14) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (360 : Int) ∧ bh 4 = (1056 : Int) ∧ bh 2 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 11 ∧ boundary right = 12 ∧ boundary left < boundary right := by
  decide +kernel
