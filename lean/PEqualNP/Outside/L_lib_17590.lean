import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_17590 :
    let edges : List (Nat × Nat) := [(0,1),(0,5),(0,10),(1,3),(1,5),(1,11),(2,3),(2,8),(3,5),(3,6),(3,10),(4,5),(4,6),(5,6),(5,8),(6,10),(7,8),(7,9),(7,10),(8,10),(9,10),(9,11),(10,11)]; let x : List Int := [1,3,1,2,-2,-1,-2,-3,0,2,1,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,1,2,8,9,11]; let right : List Nat := [1,3,4,9,10,11]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 12) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (215 : Int) ∧ bh 4 = (659 : Int) ∧ bh 2 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 11 ∧ boundary right = 12 ∧ boundary left < boundary right := by
  decide +kernel
