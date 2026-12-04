import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12246 :
    let edges : List (Nat × Nat) := [(0,3),(1,2),(2,5),(2,7),(3,4),(4,7),(5,6)]; let x : List Int := [-1,-3,1,0,-2,-1,1,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-14 : Int) ∧ d - a = (46 : Int) ∧ bh 4 = (403 : Int) := by
  decide +kernel
