import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12295 :
    let edges : List (Nat × Nat) := [(0,6),(1,3),(1,4),(1,5),(1,7),(2,6),(2,8),(3,6),(3,7),(4,5),(4,8),(5,7),(7,8)]; let x : List Int := [2,3,2,-2,2,-3,3,3,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-2 : Int) ∧ d - a = (176 : Int) ∧ bh 4 = (1022 : Int) := by
  decide +kernel
