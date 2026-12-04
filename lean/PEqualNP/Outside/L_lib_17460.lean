import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17460 :
  let edges : List (Nat × Nat) := [(0,8),(0,9),(1,3),(1,5),(1,7),(1,8),(1,9),(2,5),(2,7),(2,9),(3,4),(3,5),(3,7),(3,8),(3,9),(4,6),(4,8),(5,6),(5,9),(6,7),(7,9)]; let x : List Int := [3,-3,-2,1,2,1,3,1,-2,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-4 : Int) ∧ d - a = (156 : Int) ∧ bh 2 = (289 : Int) := by
  decide +kernel
