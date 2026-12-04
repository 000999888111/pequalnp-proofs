import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13694 :
    let edges : List (Nat × Nat) := [(0,2),(0,8),(0,9),(1,4),(2,7),(2,8),(3,9),(4,6),(5,6),(5,9),(6,7),(6,8),(6,9)]; let x : List Int := [1,1,-3,2,-3,-3,-3,1,3,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-30 : Int) ∧ d - a = (191 : Int) ∧ bh 3 = (699 : Int) := by
  decide +kernel
