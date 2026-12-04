import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_16022 :
    let edges : List (Nat × Nat) := [(0,1),(0,3),(0,4),(0,5),(0,7),(0,10),(0,11),(1,4),(1,5),(1,6),(2,4),(2,5),(2,10),(2,11),(3,4),(3,6),(3,7),(3,10),(4,5),(4,8),(4,10),(4,11),(5,6),(5,7),(6,8),(6,11),(7,8),(7,11),(8,10),(9,10),(9,11),(10,11)]; let x : List Int := [1,1,-2,0,-3,1,-2,-3,-2,1,-1,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,1,3,4,5,8]; let right : List Nat := [0,3,6,7,9,10]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 12) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 3 = (373 : Int) ∧ bh 4 = (592 : Int) ∧ bh 3 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 16 ∧ boundary right = 17 ∧ boundary left < boundary right := by
  decide +kernel
