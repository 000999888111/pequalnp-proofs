import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12982 :
    let edges : List (Nat × Nat) := [(0,1),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(2,4),(2,5),(2,7),(3,7),(4,6),(4,7),(5,7),(6,7)]; let x : List Int := [-3,2,0,-1,-1,-3,-1,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (4 : Int) ∧ d - a = (113 : Int) ∧ bh 3 = (313 : Int) := by
  decide +kernel
