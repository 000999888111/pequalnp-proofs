import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12162 :
    let edges : List (Nat × Nat) := [(0,5),(0,9),(1,7),(1,8),(1,9),(2,3),(2,5),(2,7),(2,9),(3,4),(3,7),(3,9),(4,5),(4,6),(4,8),(4,9),(5,7),(5,8),(5,9),(6,7),(7,8),(8,9)]; let x : List Int := [-2,3,-2,0,0,-3,-2,3,0,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (8 : Int) ∧ d - a = (166 : Int) ∧ bh 3 = (470 : Int) := by
  decide +kernel
