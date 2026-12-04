import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12267 :
    let edges : List (Nat × Nat) := [(0,1),(0,5),(1,3),(1,5),(2,3),(2,6),(3,4),(4,5),(6,7)]; let x : List Int := [0,3,-1,-2,-3,-3,1,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (8 : Int) ∧ d - a = (89 : Int) ∧ bh 4 = (695 : Int) := by
  decide +kernel
