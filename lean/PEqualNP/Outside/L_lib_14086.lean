import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14086 :
    let edges : List (Nat × Nat) := [(0,5),(0,6),(1,2),(1,3),(1,4),(1,9),(2,3),(2,4),(2,6),(4,6),(4,7),(4,9),(5,6),(5,7),(8,9)]; let x : List Int := [-3,0,-3,-3,0,2,-3,0,-2,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (26 : Int) ∧ d - a = (101 : Int) ∧ bh 3 = (409 : Int) := by
  decide +kernel
