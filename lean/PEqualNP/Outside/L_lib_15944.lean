import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_15944 :
    let edges : List (Nat × Nat) := [(0,1),(0,4),(1,8),(1,9),(1,10),(2,4),(2,5),(3,5),(3,6),(3,10),(4,5),(4,8),(4,10),(6,9),(6,10),(7,8),(9,10)]; let x : List Int := [2,0,-3,0,2,3,1,-3,-1,3,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,1,5,7,9]; let right : List Nat := [0,1,3,4,9]; let sizeOK := fun (s : List Nat) => s.length = 5 ∧ s.Nodup ∧ s.all (fun v => v < 11) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (257 : Int) ∧ bh 3 = (489 : Int) ∧ bh 2 < bh 3 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 9 ∧ boundary right = 11 ∧ boundary left < boundary right := by
  decide +kernel
