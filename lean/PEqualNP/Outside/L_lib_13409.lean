import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13409 :
    let edges : List (Nat × Nat) := [(0,1),(0,8),(1,6),(1,7),(2,4),(2,6),(2,7),(2,8),(3,6),(3,8),(4,5),(5,9),(6,7),(6,8),(6,9)]; let x : List Int := [1,2,-3,0,-2,1,-3,1,0,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (6 : Int) ∧ d - a = (113 : Int) ∧ bh 3 = (341 : Int) := by
  decide +kernel
