import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16173 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,9),(1,2),(2,4),(2,6),(2,7),(3,4),(3,5),(3,7),(3,10),(4,5),(4,8),(5,9),(6,7),(7,10)]; let x : List Int := [-2,3,1,-1,0,1,-1,1,0,3,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,4,8,9,10]; let right : List Nat := [1,5,6,7,10]; let sizeOK := fun (s : List Nat) => s.length = 5 ∧ s.Nodup ∧ s.all (fun v => v < 11) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 3 = (348 : Int) ∧ bh 4 = (559 : Int) ∧ bh 3 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 8 ∧ boundary right = 9 ∧ boundary left < boundary right := by
  decide +kernel
