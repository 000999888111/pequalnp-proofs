import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17579 :
    let edges : List (Nat × Nat) := [(0,2),(1,4),(1,5),(1,6),(1,9),(2,3),(2,5),(2,8),(2,9),(3,7),(3,8),(3,9),(4,6),(5,7),(6,7)]; let x : List Int := [3,3,1,-3,-1,1,3,-2,-2,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (14 : Int) ∧ d - a = (136 : Int) ∧ bh 3 = (516 : Int) := by
  decide +kernel
