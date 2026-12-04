import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12953 :
    let edges : List (Nat × Nat) := [(0,6),(0,7),(0,8),(1,6),(1,8),(2,4),(3,4),(3,5),(3,6),(3,7),(4,7),(4,8),(5,6),(5,8),(6,8),(7,8)]; let x : List Int := [2,-2,-3,2,2,-1,1,2,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (42 : Int) ∧ d - a = (97 : Int) ∧ bh 4 = (571 : Int) := by
  decide +kernel
