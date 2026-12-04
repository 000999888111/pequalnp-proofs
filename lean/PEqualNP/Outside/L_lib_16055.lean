import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16055 :
    let edges : List (Nat × Nat) := [(0,3),(0,5),(0,7),(1,6),(2,3),(2,6),(2,10),(3,5),(3,7),(3,9),(4,8),(4,9),(5,9),(7,8)]; let x : List Int := [0,2,2,-3,1,3,2,2,2,2,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [4,5,7,8,9]; let right : List Nat := [1,2,5,8,10]; let sizeOK := fun (s : List Nat) => s.length = 5 ∧ s.Nodup ∧ s.all (fun v => v < 11) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (275 : Int) ∧ bh 3 = (501 : Int) ∧ bh 2 < bh 3 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 5 ∧ boundary right = 8 ∧ boundary left < boundary right := by
  decide +kernel
