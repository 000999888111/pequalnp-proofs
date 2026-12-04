import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17509 :
    let edges : List (Nat × Nat) := [(0,5),(0,8),(1,3),(1,8),(2,9),(3,5),(3,9),(4,7),(4,9),(5,9),(6,7),(6,8),(6,9)]; let x : List Int := [-2,2,2,2,-3,3,1,3,1,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (8 : Int) ∧ d - a = (98 : Int) ∧ bh 2 = (228 : Int) := by
  decide +kernel
