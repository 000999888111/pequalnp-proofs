import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_15926 :
    let edges : List (Nat × Nat) := [(0,8),(1,4),(2,3),(2,5),(2,7),(3,4),(3,7),(4,10),(5,6),(5,7),(5,8),(5,9),(6,10),(7,9),(7,10),(8,9)]; let x : List Int := [-1,-3,-1,3,0,-1,1,-2,-1,3,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,3,5,7,8]; let right : List Nat := [1,2,4,6,8]; let sizeOK := fun (s : List Nat) => s.length = 5 ∧ s.Nodup ∧ s.all (fun v => v < 11) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (281 : Int) ∧ bh 3 = (507 : Int) ∧ bh 2 < bh 3 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 9 ∧ boundary right = 10 ∧ boundary left < boundary right := by
  decide +kernel
