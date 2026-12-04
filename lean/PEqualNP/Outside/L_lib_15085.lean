import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_15085 :
    let edges : List (Nat × Nat) := [(0,3),(0,5),(0,10),(1,3),(1,4),(1,7),(1,9),(2,5),(2,9),(3,4),(3,7),(3,10),(4,8),(4,10),(5,6),(5,9)]; let x : List Int := [3,-2,-3,1,-3,2,0,2,1,1,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,2,5,8,9]; let right : List Nat := [0,1,5,7,10]; let sizeOK := fun (s : List Nat) => s.length = 5 ∧ s.Nodup ∧ s.all (fun v => v < 11) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (274 : Int) ∧ bh 4 = (802 : Int) ∧ bh 2 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 5 ∧ boundary right = 10 ∧ boundary left < boundary right := by
  decide +kernel
