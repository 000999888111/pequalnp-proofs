import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17397 :
  let edges : List (Nat × Nat) := [(0,1),(0,7),(1,6),(1,8),(2,8),(3,6),(3,8),(3,9),(4,6),(4,8),(4,9),(5,8)]; let x : List Int := [-1,1,0,1,-3,1,1,3,-1,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-18 : Int) ∧ d - a = (79 : Int) ∧ bh 3 = (339 : Int) := by
  decide +kernel
