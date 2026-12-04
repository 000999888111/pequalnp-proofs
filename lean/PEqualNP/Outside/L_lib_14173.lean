import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14173 :
    let edges : List (Nat × Nat) := [(0,4),(0,5),(0,6),(0,7),(1,3),(1,4),(1,5),(1,6),(1,8),(1,9),(2,3),(2,5),(2,6),(2,7),(3,4),(3,7),(3,8),(3,9),(4,6),(4,7),(4,9),(5,6)]; let x : List Int := [0,-1,3,-3,-1,-3,2,0,2,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-70 : Int) ∧ d - a = (263 : Int) ∧ bh 2 = (471 : Int) := by
  decide +kernel
