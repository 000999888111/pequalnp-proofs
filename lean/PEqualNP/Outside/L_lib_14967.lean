import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14967 :
    let edges : List (Nat × Nat) := [(0,3),(0,5),(0,7),(1,7),(2,8),(2,9),(2,10),(4,7),(5,9),(5,11),(6,7),(8,9)]; let x : List Int := [1,0,1,-2,0,1,-1,2,-2,0,2,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,3,4,6,7,9]; let right : List Nat := [3,4,5,7,9,10]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 12) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (130 : Int) ∧ bh 3 = (256 : Int) ∧ bh 2 < bh 3 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 5 ∧ boundary right = 9 ∧ boundary left < boundary right := by
  decide +kernel
