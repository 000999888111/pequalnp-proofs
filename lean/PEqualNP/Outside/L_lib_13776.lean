import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13776 :
    let edges : List (Nat × Nat) := [(0,2),(0,4),(0,7),(1,6),(3,6),(3,7),(5,6)]; let x : List Int := [-2,-1,2,-1,2,-1,1,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-22 : Int) ∧ d - a = (49 : Int) ∧ bh 3 = (221 : Int) := by
  decide +kernel
