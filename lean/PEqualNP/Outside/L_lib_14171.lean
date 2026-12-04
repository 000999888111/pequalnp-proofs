import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14171 :
    let edges : List (Nat × Nat) := [(0,5),(1,2),(2,3),(2,4),(2,5),(3,5),(3,6),(3,7)]; let x : List Int := [0,-2,-1,2,-2,-1,-1,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (2 : Int) ∧ d - a = (31 : Int) ∧ bh 3 = (155 : Int) := by
  decide +kernel
