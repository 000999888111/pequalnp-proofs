import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13064 :
  let edges : List (Nat × Nat) := [(0,2),(0,7),(1,2),(1,4),(1,7),(2,3),(2,7),(3,6),(4,6),(5,6),(6,7)]; let x : List Int := [-3,-1,1,-2,-3,1,-1,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-22 : Int) ∧ d - a = (114 : Int) ∧ bh 3 = (438 : Int) := by
  decide +kernel
