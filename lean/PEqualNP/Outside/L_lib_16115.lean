import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16115 :
    let edges : List (Nat × Nat) := [(0,3),(0,8),(0,9),(1,2),(1,4),(2,7),(2,8),(3,5),(3,10),(4,6),(4,7),(4,10),(5,8),(5,9),(6,10)]; let x : List Int := [2,0,2,-2,-2,-1,-1,3,-2,-3,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [2,4,5,7,8]; let right : List Nat := [2,3,5,7,10]; let sizeOK := fun (s : List Nat) => s.length = 5 ∧ s.Nodup ∧ s.all (fun v => v < 11) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 3 = (479 : Int) ∧ bh 4 = (777 : Int) ∧ bh 3 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 7 ∧ boundary right = 8 ∧ boundary left < boundary right := by
  decide +kernel
