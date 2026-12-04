import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12973 :
    let edges : List (Nat × Nat) := [(0,4),(0,7),(0,8),(1,3),(1,6),(1,8),(2,6),(3,4),(3,5),(3,6),(3,7),(4,8),(5,6)]; let x : List Int := [-1,-1,-3,-1,-2,-3,-3,2,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (48 : Int) ∧ d - a = (49 : Int) ∧ bh 2 = (118 : Int) := by
  decide +kernel
