import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17661 :
    let edges : List (Nat × Nat) := [(0,6),(1,4),(1,5),(1,7),(1,9),(1,10),(2,6),(2,9),(3,4),(3,9),(4,7),(4,8),(5,7),(5,9),(6,9),(7,10)]; let x : List Int := [3,1,0,2,-1,2,-2,-2,2,0,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [2,3,4,8,10]; let right : List Nat := [2,3,7,8,10]; let sizeOK := fun (s : List Nat) => s.length = 5 ∧ s.Nodup ∧ s.all (fun v => v < 11) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (224 : Int) ∧ bh 4 = (664 : Int) ∧ bh 2 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 7 ∧ boundary right = 9 ∧ boundary left < boundary right := by
  decide +kernel
