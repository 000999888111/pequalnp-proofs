import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13028 :
    let edges : List (Nat × Nat) := [(0,1),(0,3),(0,6),(0,7),(0,9),(1,3),(1,7),(1,8),(1,9),(2,4),(2,5),(2,6),(2,7),(2,8),(3,5),(3,8),(3,9),(4,7),(4,8),(5,6),(5,7),(5,9),(6,8),(7,8),(7,9)]; let x : List Int := [-2,1,-1,0,2,3,2,0,-2,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-30 : Int) ∧ d - a = (157 : Int) ∧ bh 4 = (652 : Int) := by
  decide +kernel
