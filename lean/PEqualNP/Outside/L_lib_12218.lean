import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12218 :
    let edges : List (Nat × Nat) := [(0,2),(0,4),(1,4),(1,5),(1,9),(2,7),(2,9),(3,4),(4,5),(4,8),(5,8),(6,8),(6,9)]; let x : List Int := [3,2,0,1,-3,1,0,2,-3,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-30 : Int) ∧ d - a = (143 : Int) ∧ bh 3 = (507 : Int) := by
  decide +kernel
