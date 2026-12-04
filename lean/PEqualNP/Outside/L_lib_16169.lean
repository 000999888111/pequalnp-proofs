import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16169 :
    let edges : List (Nat × Nat) := [(0,8),(1,10),(1,12),(2,4),(2,7),(2,8),(2,10),(3,9),(5,10),(6,8),(6,12),(9,11),(11,12)]; let x : List Int := [2,-1,1,-3,1,3,1,-1,-2,3,-1,0,-3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,6,8,9,10,11]; let right : List Nat := [0,2,5,9,11,12]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 13) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (322 : Int) ∧ bh 3 = (612 : Int) ∧ bh 2 < bh 3 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 7 ∧ boundary right = 9 ∧ boundary left < boundary right := by
  decide +kernel
