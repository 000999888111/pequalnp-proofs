import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12177 :
    let edges : List (Nat × Nat) := [(0,5),(0,7),(0,8),(1,2),(1,3),(1,5),(1,7),(2,4),(3,8),(4,6),(4,8),(5,6),(6,7),(7,8)]; let x : List Int := [-3,2,-2,-3,-2,1,-2,1,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-44 : Int) ∧ d - a = (160 : Int) ∧ bh 2 = (324 : Int) := by
  decide +kernel
