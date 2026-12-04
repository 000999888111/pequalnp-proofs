import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17380 :
  let edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,8),(0,9),(1,5),(1,6),(1,7),(2,8),(3,4),(3,9),(4,5),(4,6),(4,8),(5,8),(7,8)]; let x : List Int := [-2,-3,1,-1,-1,3,2,-3,2,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-12 : Int) ∧ d - a = (176 : Int) ∧ bh 2 = (326 : Int) := by
  decide +kernel
