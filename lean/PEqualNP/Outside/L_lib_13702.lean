import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13702 :
    let edges : List (Nat × Nat) := [(0,5),(0,7),(0,9),(1,4),(1,6),(2,7),(3,6),(3,7),(3,9),(4,7),(4,8),(5,9),(6,7),(6,8)]; let x : List Int := [-1,-2,-1,-1,0,-3,-2,3,0,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (8 : Int) ∧ d - a = (98 : Int) ∧ bh 3 = (346 : Int) := by
  decide +kernel
