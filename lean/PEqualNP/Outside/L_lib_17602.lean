import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17602 :
    let edges : List (Nat × Nat) := [(0,1),(0,5),(1,5),(1,8),(2,7),(2,9),(3,5),(3,10),(3,11),(4,6),(4,8),(4,10),(5,6),(5,7),(6,7),(6,9)]; let x : List Int := [0,0,3,0,2,1,0,-2,2,3,1,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [0,1,2,5,7,11]; let right : List Nat := [0,2,3,4,6,8]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 12) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 3 = (289 : Int) ∧ bh 4 = (499 : Int) ∧ bh 3 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 6 ∧ boundary right = 12 ∧ boundary left < boundary right := by
  decide +kernel
