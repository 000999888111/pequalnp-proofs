import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14895 :
    let edges : List (Nat × Nat) := [(0,1),(0,6),(0,9),(1,10),(2,4),(2,10),(3,7),(5,6),(5,8),(5,10),(6,7),(6,9)]; let x : List Int := [0,-3,-1,-2,-2,0,-3,-2,-1,-2,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,2,3,7,10]; let right : List Nat := [3,4,5,9,10]; let sizeOK := fun (s : List Nat) => s.length = 5 ∧ s.Nodup ∧ s.all (fun v => v < 11) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (107 : Int) ∧ bh 4 = (463 : Int) ∧ bh 2 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 7 ∧ boundary right = 8 ∧ boundary left < boundary right := by
  decide +kernel
