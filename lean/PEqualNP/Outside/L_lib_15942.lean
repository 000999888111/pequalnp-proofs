import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_15942 :
    let edges : List (Nat × Nat) := [(0,2),(0,4),(0,5),(0,6),(0,8),(0,10),(1,5),(1,6),(1,7),(1,9),(1,10),(2,5),(2,7),(3,6),(4,7),(5,6),(6,8)]; let x : List Int := [3,-1,3,2,1,3,2,-1,2,1,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,6,8,9,10]; let right : List Nat := [3,5,7,9,10]; let sizeOK := fun (s : List Nat) => s.length = 5 ∧ s.Nodup ∧ s.all (fun v => v < 11) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (98 : Int) ∧ bh 4 = (430 : Int) ∧ bh 2 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 8 ∧ boundary right = 11 ∧ boundary left < boundary right := by
  decide +kernel
