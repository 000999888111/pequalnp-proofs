import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12964 :
    let edges : List (Nat × Nat) := [(0,2),(0,4),(0,6),(0,8),(0,9),(1,2),(1,3),(1,7),(1,9),(2,3),(2,5),(2,7),(3,7),(4,6),(4,7),(5,6),(5,7),(7,8),(7,9)]; let x : List Int := [-3,1,-2,1,2,0,-1,3,0,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (10 : Int) ∧ d - a = (143 : Int) ∧ bh 4 = (563 : Int) := by
  decide +kernel
