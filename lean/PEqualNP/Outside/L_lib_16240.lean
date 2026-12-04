import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16240 :
    let edges : List (Nat × Nat) := [(0,1),(0,3),(0,4),(0,8),(0,10),(1,9),(2,7),(2,10),(3,4),(3,6),(3,10),(4,6),(4,8),(5,6),(6,8),(7,10)]; let x : List Int := [1,3,-1,2,2,0,2,3,0,1,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,1,7,9,10]; let right : List Nat := [0,1,7,8,9]; let sizeOK := fun (s : List Nat) => s.length = 5 ∧ s.Nodup ∧ s.all (fun v => v < 11) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (102 : Int) ∧ bh 4 = (414 : Int) ∧ bh 2 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 6 ∧ boundary right = 7 ∧ boundary left < boundary right := by
  decide +kernel
