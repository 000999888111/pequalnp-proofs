import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12204 :
    let edges : List (Nat × Nat) := [(0,5),(0,8),(1,7),(1,9),(2,4),(2,7),(3,5),(3,7),(4,7),(4,8),(5,6),(5,9),(7,9),(8,9)]; let x : List Int := [-3,-1,-1,2,2,-3,-1,0,-3,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (0 : Int) ∧ d - a = (110 : Int) ∧ bh 4 = (695 : Int) := by
  decide +kernel
