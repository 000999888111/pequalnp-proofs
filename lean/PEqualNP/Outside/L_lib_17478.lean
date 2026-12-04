import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17478 :
  let edges : List (Nat × Nat) := [(0,1),(0,3),(0,4),(0,5),(0,7),(1,2),(1,4),(1,5),(1,6),(1,7),(2,3),(2,7),(3,4),(3,5),(3,6),(3,7),(4,5),(4,7),(5,6)]; let x : List Int := [1,2,2,2,0,-1,0,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (14 : Int) ∧ d - a = (56 : Int) ∧ bh 4 = (224 : Int) := by
  decide +kernel
