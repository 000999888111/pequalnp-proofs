import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13305 :
    let edges : List (Nat × Nat) := [(0,1),(1,6),(2,3),(2,5),(2,7),(3,7),(4,5),(4,6),(5,7),(6,7),(7,8)]; let x : List Int := [-3,3,0,1,3,2,1,1,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (14 : Int) ∧ d - a = (53 : Int) ∧ bh 3 = (297 : Int) := by
  decide +kernel
