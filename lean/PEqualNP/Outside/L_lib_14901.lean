import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14901 :
    let edges : List (Nat × Nat) := [(0,2),(0,5),(0,11),(1,2),(2,9),(3,5),(3,8),(3,11),(4,5),(4,6),(5,8),(6,7),(6,10),(7,11)]; let x : List Int := [1,-2,2,2,-3,2,-1,2,-2,-2,-3,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,3,4,5,7,8]; let right : List Nat := [0,1,4,7,9,11]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 12) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (265 : Int) ∧ bh 4 = (889 : Int) ∧ bh 2 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 6 ∧ boundary right = 8 ∧ boundary left < boundary right := by
  decide +kernel
