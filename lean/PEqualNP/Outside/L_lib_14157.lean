import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14157 :
    let edges : List (Nat × Nat) := [(0,5),(0,6),(0,7),(1,3),(1,4),(1,5),(1,6),(1,7),(2,7),(3,4),(3,5),(3,7),(4,5),(4,6),(4,7),(5,7),(6,7)]; let x : List Int := [-1,3,0,3,-3,-3,-1,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-28 : Int) ∧ d - a = (206 : Int) ∧ bh 2 = (348 : Int) := by
  decide +kernel
