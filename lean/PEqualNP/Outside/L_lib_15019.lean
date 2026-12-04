import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_15019 :
    let edges : List (Nat × Nat) := [(0,10),(0,12),(1,2),(1,5),(1,9),(2,8),(3,4),(3,8),(3,12),(4,7),(5,8),(6,7),(6,8),(10,11)]; let x : List Int := [-2,-3,2,-1,2,1,0,3,1,2,-3,2,-3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,3,6,9,10,12]; let right : List Nat := [0,1,6,8,9,12]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 13) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (299 : Int) ∧ bh 3 = (594 : Int) ∧ bh 2 < bh 3 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 6 ∧ boundary right = 8 ∧ boundary left < boundary right := by
  decide +kernel
