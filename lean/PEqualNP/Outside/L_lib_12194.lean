import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12194 :
    let edges : List (Nat × Nat) := [(0,3),(0,4),(0,6),(1,4),(1,7),(2,5),(2,6),(4,6)]; let x : List Int := [-3,-1,2,-3,-2,2,-2,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (56 : Int) ∧ d - a = (19 : Int) ∧ bh 3 = (195 : Int) := by
  decide +kernel
