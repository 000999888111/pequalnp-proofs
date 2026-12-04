import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13784 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,7),(0,8),(0,9),(1,7),(1,8),(2,3),(2,4),(2,5),(2,6),(2,7),(3,5),(3,8),(3,9),(4,5),(4,7),(4,8),(5,6),(5,7),(5,9),(6,8),(6,9)]; let x : List Int := [-2,-2,1,2,-2,0,-2,-2,-3,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (36 : Int) ∧ d - a = (159 : Int) ∧ bh 2 = (252 : Int) := by
  decide +kernel
