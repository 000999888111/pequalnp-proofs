import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17392 :
  let edges : List (Nat × Nat) := [(0,2),(0,4),(0,7),(1,4),(1,5),(1,6),(1,7),(2,3),(2,4),(2,5),(2,7),(2,8),(3,4),(3,5),(3,6),(3,8),(5,6),(5,7),(5,8),(7,8)]; let x : List Int := [3,3,2,3,2,3,3,3,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (236 : Int) ∧ d - a = (38 : Int) ∧ bh 2 = (-12 : Int) := by
  decide +kernel
