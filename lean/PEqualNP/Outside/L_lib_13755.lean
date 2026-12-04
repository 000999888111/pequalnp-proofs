import PEqualNP.Defs

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_13755 :
    let edges : List (Nat × Nat) := [(0,5),(0,7),(1,4),(2,5),(2,8),(3,8),(4,5),(4,6),(4,7),(4,8),(5,6),(5,7),(6,7),(6,8),(7,8)]; let x : List Int := [-3,0,0,-1,-2,-1,0,0,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (10 : Int) ∧ d - a = (34 : Int) ∧ bh 2 = (69 : Int) := by
  decide +kernel
