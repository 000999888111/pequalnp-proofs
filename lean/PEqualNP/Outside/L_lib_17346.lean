import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17346 :
  let edges : List (Nat × Nat) := [(0,5),(0,6),(1,2),(1,4),(1,5),(1,6),(1,7),(1,8),(2,6),(2,9),(3,6),(3,9),(4,5),(4,7),(4,9),(5,9),(6,7),(6,8),(7,8),(7,9)]; let x : List Int := [-2,0,2,-2,-2,0,2,-2,0,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-8 : Int) ∧ d - a = (96 : Int) ∧ bh 2 = (176 : Int) := by
  decide +kernel
