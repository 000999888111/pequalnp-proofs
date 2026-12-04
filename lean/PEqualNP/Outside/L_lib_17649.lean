import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17649 :
    let edges : List (Nat × Nat) := [(0,1),(0,4),(0,6),(0,8),(0,10),(1,2),(1,9),(2,4),(2,5),(3,8),(3,9),(4,6),(5,7),(6,9),(6,10),(7,10)]; let x : List Int := [-2,-2,-3,0,0,3,-3,-3,2,-2,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [1,3,7,9,10]; let right : List Nat := [1,2,4,7,10]; let sizeOK := fun (s : List Nat) => s.length = 5 ∧ s.Nodup ∧ s.all (fun v => v < 11) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 3 = (683 : Int) ∧ bh 4 = (1099 : Int) ∧ bh 3 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 7 ∧ boundary right = 8 ∧ boundary left < boundary right := by
  decide +kernel
