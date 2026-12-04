import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17631 :
    let edges : List (Nat × Nat) := [(0,3),(0,7),(1,2),(2,4),(2,6),(2,8),(2,9),(3,5),(3,8),(3,9),(3,10),(4,6),(4,8),(6,7),(7,9),(9,11)]; let x : List Int := [3,1,1,-1,-2,-3,1,1,-1,-3,1,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [1,2,4,6,8,9]; let right : List Nat := [0,1,4,5,7,8]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 12) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (250 : Int) ∧ bh 3 = (472 : Int) ∧ bh 2 < bh 3 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 5 ∧ boundary right = 9 ∧ boundary left < boundary right := by
  decide +kernel
