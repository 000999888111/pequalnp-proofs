import PEqualNP.Defs

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_17449 : let edges : List (Nat × Nat) := [(0,2),(0,4),(0,6),(0,7),(0,9),(1,7),(1,8),(1,9),(2,5),(3,5),(3,7),(4,6),(4,7),(4,8),(5,8),(5,9),(6,7),(6,8),(7,9),(8,9)]; let x : List Int := [-2,-1,-3,1,1,-2,0,-2,0,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (20 : Int) ∧ d - a = (67 : Int) ∧ bh 4 = (367 : Int) := by
  decide +kernel
