import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14924 :
    let edges : List (Nat × Nat) := [(0,1),(0,8),(2,9),(3,4),(3,6),(5,8),(6,9),(6,10),(7,10),(8,9)]; let x : List Int := [0,-1,2,2,2,2,0,1,-2,-3,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [4,5,7,8,10]; let right : List Nat := [1,4,7,8,10]; let sizeOK := fun (s : List Nat) => s.length = 5 ∧ s.Nodup ∧ s.all (fun v => v < 11) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 3 = (381 : Int) ∧ bh 4 = (655 : Int) ∧ bh 3 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 4 ∧ boundary right = 6 ∧ boundary left < boundary right := by
  decide +kernel
