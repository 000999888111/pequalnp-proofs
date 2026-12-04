import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16089 :
    let edges : List (Nat × Nat) := [(0,1),(0,8),(1,2),(1,4),(3,9),(4,9),(5,6),(5,11),(6,7),(6,11),(7,9),(8,9),(8,10),(9,10),(9,11)]; let x : List Int := [-3,-1,3,1,3,-1,-3,0,0,-2,1,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [3,4,6,7,9,10]; let right : List Nat := [2,5,6,7,9,10]; let sizeOK := fun (s : List Nat) => s.length = 6 ∧ s.Nodup ∧ s.all (fun v => v < 12) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 3 = (723 : Int) ∧ bh 4 = (1150 : Int) ∧ bh 3 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 6 ∧ boundary right = 8 ∧ boundary left < boundary right := by
  decide +kernel
