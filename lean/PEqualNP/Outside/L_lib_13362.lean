import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13362 :
    let edges : List (Nat × Nat) := [(0,4),(1,2),(1,3),(1,4),(2,4),(2,5),(2,6),(3,9),(4,6),(5,7),(6,7),(6,9),(8,9)]; let x : List Int := [-2,-3,-2,0,3,-1,1,-2,1,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-12 : Int) ∧ d - a = (137 : Int) ∧ bh 3 = (497 : Int) := by
  decide +kernel
