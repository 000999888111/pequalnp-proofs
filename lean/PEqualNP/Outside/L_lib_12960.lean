import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12960 :
    let edges : List (Nat × Nat) := [(0,3),(0,4),(1,6),(2,3),(2,5),(2,7),(3,5),(3,6),(3,7),(4,6),(4,7)]; let x : List Int := [1,-2,0,0,2,3,3,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (12 : Int) ∧ d - a = (63 : Int) ∧ bh 2 = (144 : Int) := by
  decide +kernel
