import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13309 :
    let edges : List (Nat × Nat) := [(0,2),(0,3),(0,5),(0,7),(0,9),(1,2),(1,3),(1,5),(2,3),(2,6),(2,7),(2,8),(2,9),(3,4),(3,5),(4,5),(4,8),(5,7),(5,8),(5,9),(6,7),(6,8)]; let x : List Int := [-2,-3,3,-2,-2,-1,1,-2,-2,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (2 : Int) ∧ d - a = (194 : Int) ∧ bh 3 = (542 : Int) := by
  decide +kernel
