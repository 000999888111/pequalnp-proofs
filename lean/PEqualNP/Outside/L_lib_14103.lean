import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14103 :
    let edges : List (Nat × Nat) := [(0,3),(0,7),(1,3),(1,5),(1,6),(1,7),(2,5),(2,7),(3,5),(4,5),(5,6),(6,7)]; let x : List Int := [-1,2,-2,-1,-2,2,0,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-12 : Int) ∧ d - a = (69 : Int) ∧ bh 2 = (138 : Int) := by
  decide +kernel
