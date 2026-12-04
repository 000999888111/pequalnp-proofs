import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14205 :
    let edges : List (Nat × Nat) := [(0,7),(1,2),(1,4),(1,5),(1,7),(2,3),(2,5),(2,6),(2,7),(3,6),(3,7),(4,7),(5,6),(5,7),(6,7),(6,8)]; let x : List Int := [-1,-2,2,-3,3,-2,2,-3,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-34 : Int) ∧ d - a = (216 : Int) ∧ bh 2 = (385 : Int) := by
  decide +kernel
