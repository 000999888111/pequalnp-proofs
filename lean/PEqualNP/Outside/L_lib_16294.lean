import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16294 :
    let edges : List (Nat × Nat) := [(0,9),(1,4),(1,7),(1,9),(2,3),(2,8),(2,10),(3,8),(3,10),(4,5),(4,9),(6,8),(6,10),(8,9),(9,10)]; let x : List Int := [1,-3,-3,2,-1,-2,2,2,3,-1,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,1,2,5,7]; let right : List Nat := [0,2,5,7,9]; let sizeOK := fun (s : List Nat) => s.length = 5 ∧ s.Nodup ∧ s.all (fun v => v < 11) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 3 = (519 : Int) ∧ bh 4 = (849 : Int) ∧ bh 3 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 7 ∧ boundary right = 9 ∧ boundary left < boundary right := by
  decide +kernel
