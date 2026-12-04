import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14242 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,5),(0,6),(0,7),(0,8),(1,5),(1,7),(1,8),(2,4),(2,6),(2,9),(3,4),(4,6),(5,8),(5,9),(6,9),(7,8),(7,9)]; let x : List Int := [2,-1,2,3,1,-1,-2,-2,-3,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-18 : Int) ∧ d - a = (182 : Int) ∧ bh 4 = (926 : Int) := by
  decide +kernel
