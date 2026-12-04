import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14790 :
    let edges : List (Nat × Nat) := [(0,7),(0,8),(0,10),(1,3),(1,5),(1,6),(1,8),(2,5),(4,5),(4,6),(4,7),(4,9),(5,8),(5,9),(5,10),(7,9)]; let x : List Int := [1,2,3,-2,1,1,-1,-2,-2,-3,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,1,4,6,8]; let right : List Nat := [1,2,3,7,10]; let sizeOK := fun (s : List Nat) => s.length = 5 ∧ s.Nodup ∧ s.all (fun v => v < 11) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (297 : Int) ∧ bh 4 = (869 : Int) ∧ bh 2 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 8 ∧ boundary right = 9 ∧ boundary left < boundary right := by
  decide +kernel
