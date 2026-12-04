import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14757 :
    let edges : List (Nat × Nat) := [(0,5),(0,6),(0,8),(1,10),(2,3),(2,7),(3,6),(4,8),(5,7),(5,8),(5,9),(6,7),(8,10),(9,11)]; let x : List Int := [3,-1,0,0,1,1,-2,0,-3,2,-1,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [2,3,4,7,9,11]; let right : List Nat := [0,1,2,3,6,8]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 12) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 2 = (229 : Int) ∧ bh 4 = (637 : Int) ∧ bh 2 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 5 ∧ boundary right = 7 ∧ boundary left < boundary right := by
  decide +kernel
