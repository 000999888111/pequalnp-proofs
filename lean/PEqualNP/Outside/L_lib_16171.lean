import PEqualNP.Defs

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_16171 : let edges : List (Nat × Nat) := [(0,5),(0,8),(0,9),(0,11),(1,4),(1,9),(1,10),(1,11),(2,5),(2,7),(2,9),(2,10),(2,11),(3,6),(3,7),(3,9),(3,10),(3,11),(5,6),(5,7),(5,11),(6,9),(7,9),(7,11),(8,9),(8,10)]; let x : List Int := [1,-3,0,-2,-2,-1,2,-1,-1,-2,3,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [1,2,5,6,7,10]; let right : List Nat := [1,2,4,5,6,8]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 12) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (288 : Int) ∧ bh 3 = (489 : Int) ∧ bh 2 < bh 3 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 14 ∧ boundary right = 15 ∧ boundary left < boundary right := by
  decide +kernel
