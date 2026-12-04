import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13051 :
    let edges : List (Nat × Nat) := [(0,5),(0,7),(1,3),(1,8),(2,7),(3,4),(4,6),(4,7),(5,6),(5,7),(5,8),(6,8)]; let x : List Int := [1,-2,-3,0,2,3,-3,3,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (2 : Int) ∧ d - a = (140 : Int) ∧ bh 4 = (869 : Int) := by
  decide +kernel
