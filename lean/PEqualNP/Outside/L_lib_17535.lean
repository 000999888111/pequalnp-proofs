import PEqualNP.Defs

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_17535 :
    let edges : List (Nat × Nat) := [(0,5),(0,7),(0,8),(0,9),(1,5),(1,9),(2,3),(2,6),(2,7),(2,9),(3,6),(3,7),(3,8),(4,5),(5,7),(5,8),(6,8),(6,9)]; let x : List Int := [1,1,1,-1,-2,-1,2,3,3,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (24 : Int) ∧ d - a = (103 : Int) ∧ bh 3 = (335 : Int) := by
  decide +kernel
