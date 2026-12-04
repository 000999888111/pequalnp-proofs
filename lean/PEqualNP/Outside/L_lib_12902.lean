import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12902 :
    let edges : List (Nat × Nat) := [(0,4),(0,6),(1,4),(2,7),(2,8),(3,6),(3,7),(4,7),(5,6),(5,8),(6,7),(6,8),(7,8)]; let x : List Int := [1,3,-3,-2,-2,1,-2,1,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-46 : Int) ∧ d - a = (138 : Int) ∧ bh 2 = (295 : Int) := by
  decide +kernel
