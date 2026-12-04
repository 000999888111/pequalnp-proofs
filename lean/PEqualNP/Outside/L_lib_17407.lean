import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17407 :
  let edges : List (Nat × Nat) := [(0,1),(0,2),(0,4),(0,5),(0,8),(1,3),(1,4),(1,6),(1,8),(2,3),(2,4),(2,6),(2,7),(3,4),(3,5),(3,7),(3,8),(4,5),(5,6),(5,7),(6,7),(7,8)]; let x : List Int := [-2,-1,3,2,0,0,1,0,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (8 : Int) ∧ d - a = (106 : Int) ∧ bh 4 = (427 : Int) := by
  decide +kernel
