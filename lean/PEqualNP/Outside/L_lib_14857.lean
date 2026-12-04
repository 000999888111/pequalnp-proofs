import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14857 :
    let edges : List (Nat × Nat) := [(0,4),(0,6),(0,8),(0,9),(1,3),(1,4),(1,8),(2,4),(2,7),(2,9),(3,4),(3,5),(3,9),(4,6),(7,10)]; let x : List Int := [1,2,0,0,3,-3,1,-2,-1,-3,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,5,6,9,10]; let right : List Nat := [1,4,5,7,10]; let sizeOK := fun (s : List Nat) => s.length = 5 ∧ s.Nodup ∧ s.all (fun v => v < 11) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (195 : Int) ∧ bh 3 = (383 : Int) ∧ bh 2 < bh 3 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 7 ∧ boundary right = 8 ∧ boundary left < boundary right := by
  decide +kernel
