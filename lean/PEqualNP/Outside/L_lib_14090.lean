import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14090 :
    let edges : List (Nat × Nat) := [(0,2),(0,3),(0,7),(1,3),(1,4),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5),(4,6),(4,7),(6,7)]; let x : List Int := [2,0,-3,-3,-1,2,3,-3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-52 : Int) ∧ d - a = (208 : Int) ∧ bh 4 = (1039 : Int) := by
  decide +kernel
