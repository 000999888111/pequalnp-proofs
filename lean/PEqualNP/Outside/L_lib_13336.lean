import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13336 :
    let edges : List (Nat × Nat) := [(0,5),(0,6),(0,7),(0,8),(1,3),(1,5),(1,9),(2,3),(2,4),(2,7),(3,7),(3,9),(4,5),(4,6),(4,7),(5,9),(6,7),(6,8),(6,9),(7,9)]; let x : List Int := [0,0,0,0,-3,0,3,-2,0,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-20 : Int) ∧ d - a = (130 : Int) ∧ bh 4 = (535 : Int) := by
  decide +kernel
