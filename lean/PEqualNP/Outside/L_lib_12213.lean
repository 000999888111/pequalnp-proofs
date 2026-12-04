import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12213 :
    let edges : List (Nat × Nat) := [(0,3),(0,4),(0,5),(0,7),(1,6),(1,7),(1,8),(2,4),(2,6),(2,8),(2,9),(3,7),(4,7),(4,8),(4,9),(5,8),(6,7),(6,9),(7,8)]; let x : List Int := [-2,2,1,-3,0,1,-2,3,-1,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-54 : Int) ∧ d - a = (208 : Int) ∧ bh 3 = (652 : Int) := by
  decide +kernel
