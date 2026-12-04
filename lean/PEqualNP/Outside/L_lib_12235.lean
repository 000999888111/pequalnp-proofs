import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12235 :
    let edges : List (Nat × Nat) := [(0,9),(1,3),(1,6),(1,7),(2,4),(2,5),(2,8),(2,9),(4,6),(5,7)]; let x : List Int := [1,-1,1,-3,-2,3,1,-2,-2,-3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-22 : Int) ∧ d - a = (97 : Int) ∧ bh 3 = (485 : Int) := by
  decide +kernel
