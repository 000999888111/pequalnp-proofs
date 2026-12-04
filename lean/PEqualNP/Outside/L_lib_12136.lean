import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12136 :
    let edges : List (Nat × Nat) := [(0,2),(0,3),(0,7),(1,3),(1,4),(1,5),(1,6),(1,7),(2,3),(2,4),(2,7),(2,8),(3,5),(3,6),(3,8),(4,7),(4,8),(5,6),(5,8),(5,9),(6,7),(6,8),(7,9)]; let x : List Int := [-2,-3,3,3,3,1,3,3,-3,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-88 : Int) ∧ d - a = (437 : Int) ∧ bh 4 = (1781 : Int) := by
  decide +kernel
