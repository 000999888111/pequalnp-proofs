import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14154 :
    let edges : List (Nat × Nat) := [(0,2),(0,4),(0,8),(0,9),(1,3),(1,5),(1,6),(1,8),(1,9),(2,3),(2,5),(2,7),(2,8),(3,4),(3,6),(3,8),(3,9),(4,7),(4,8),(4,9),(5,7),(5,9),(6,7),(7,8)]; let x : List Int := [-3,-3,-2,-1,-1,-2,-3,-1,-2,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (74 : Int) ∧ d - a = (155 : Int) ∧ bh 4 = (698 : Int) := by
  decide +kernel
