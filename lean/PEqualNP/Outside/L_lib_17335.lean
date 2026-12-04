import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17335 :
    let edges : List (Nat × Nat) := [(0,7),(0,8),(1,5),(2,3),(2,5),(3,5),(3,7),(4,7),(4,8),(5,6),(5,8),(7,8)]; let x : List Int := [-3,-1,-2,-1,-2,-3,0,1,-3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (58 : Int) ∧ d - a = (65 : Int) ∧ bh 4 = (461 : Int) := by
  decide +kernel
