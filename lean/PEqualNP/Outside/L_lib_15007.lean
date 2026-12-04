import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_15007 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,7),(0,10),(1,6),(1,8),(2,8),(3,7),(3,9),(4,6),(4,8),(4,10),(5,6),(5,7),(5,8),(8,10)]; let x : List Int := [0,1,0,-3,-3,-3,3,-1,0,1,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,4,8,9,10]; let right : List Nat := [0,3,4,7,8]; let sizeOK := fun (s : List Nat) => s.length = 5 ∧ s.Nodup ∧ s.all (fun v => v < 11) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 3 = (490 : Int) ∧ bh 4 = (787 : Int) ∧ bh 3 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 8 ∧ boundary right = 11 ∧ boundary left < boundary right := by
  decide +kernel
