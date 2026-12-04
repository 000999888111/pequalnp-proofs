import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14184 :
    let edges : List (Nat × Nat) := [(0,9),(1,2),(1,5),(1,9),(3,7),(4,8),(5,6),(5,7),(5,9),(7,8)]; let x : List Int := [-3,-1,-3,0,3,-2,2,0,3,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (8 : Int) ∧ d - a = (63 : Int) ∧ bh 3 = (415 : Int) := by
  decide +kernel
