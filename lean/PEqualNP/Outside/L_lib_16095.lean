import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16095 :
    let edges : List (Nat × Nat) := [(0,7),(1,3),(1,4),(1,5),(2,3),(2,5),(2,9),(3,8),(3,9),(4,8),(4,10),(5,6),(5,9),(5,10),(7,9),(8,10)]; let x : List Int := [-2,-3,-1,-2,0,-1,1,1,-1,3,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [1,4,5,6,8]; let right : List Nat := [3,6,7,8,9]; let sizeOK := fun (s : List Nat) => s.length = 5 ∧ s.Nodup ∧ s.all (fun v => v < 11) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 3 = (468 : Int) ∧ bh 4 = (756 : Int) ∧ bh 3 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 7 ∧ boundary right = 8 ∧ boundary left < boundary right := by
  decide +kernel
