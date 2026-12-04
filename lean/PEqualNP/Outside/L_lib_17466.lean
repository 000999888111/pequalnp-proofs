import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17466 :
  let edges : List (Nat × Nat) := [(0,2),(0,4),(0,7),(1,2),(1,5),(1,7),(2,5),(2,7),(3,4),(3,5),(3,6),(3,7),(4,6),(4,7),(4,8),(5,7),(5,8),(6,8),(7,8)]; let x : List Int := [3,0,-2,3,2,0,3,-2,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (24 : Int) ∧ d - a = (134 : Int) ∧ bh 3 = (406 : Int) := by
  decide +kernel
