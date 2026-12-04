import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13408 :
    let edges : List (Nat × Nat) := [(0,2),(0,5),(1,4),(1,5),(2,8),(3,6),(3,7),(4,6),(6,7),(7,8)]; let x : List Int := [1,0,-2,-2,0,-3,3,3,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-10 : Int) ∧ d - a = (118 : Int) ∧ bh 3 = (498 : Int) := by
  decide +kernel
