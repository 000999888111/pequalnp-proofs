import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12272 :
    let edges : List (Nat × Nat) := [(0,3),(0,6),(1,2),(1,6),(1,9),(2,3),(2,5),(2,9),(3,8),(4,6),(4,9),(5,6),(5,7),(7,8)]; let x : List Int := [2,-1,-1,2,3,3,-3,3,3,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (12 : Int) ∧ d - a = (159 : Int) ∧ bh 4 = (1083 : Int) := by
  decide +kernel
