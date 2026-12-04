import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12918 :
    let edges : List (Nat × Nat) := [(0,6),(1,6),(1,8),(2,3),(2,7),(2,8),(3,5),(3,7),(4,5),(4,6),(5,7)]; let x : List Int := [-3,0,-3,3,-3,1,-1,2,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (4 : Int) ∧ d - a = (97 : Int) ∧ bh 3 = (433 : Int) := by
  decide +kernel
