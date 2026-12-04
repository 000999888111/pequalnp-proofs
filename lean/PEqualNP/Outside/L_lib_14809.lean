import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14809 :
    let edges : List (Nat × Nat) := [(0,2),(0,4),(0,10),(1,6),(1,7),(1,10),(2,3),(2,4),(2,6),(2,10),(3,8),(4,5),(4,9),(5,7),(6,8),(6,9)]; let x : List Int := [2,3,-1,1,-3,2,2,0,-2,1,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; let left : List Nat := [4,5,6,8,9]; let right : List Nat := [3,6,8,9,10]; let sizeOK := fun (s : List Nat) => s.length = 5 ∧ s.Nodup ∧ s.all (fun v => v < 11) = true; let boundary := fun (s : List Nat) => (edges.filter (fun e => s.contains e.1 != s.contains e.2)).length; bh 3 = (529 : Int) ∧ bh 4 = (857 : Int) ∧ bh 3 < bh 4 ∧ sizeOK left ∧ sizeOK right ∧ boundary left = 6 ∧ boundary right = 7 ∧ boundary left < boundary right := by
  decide +kernel
