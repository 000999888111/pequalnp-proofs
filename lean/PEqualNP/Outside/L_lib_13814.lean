import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13814 :
    let edges : List (Nat × Nat) := [(0,2),(0,3),(0,4),(1,4),(1,5),(1,6),(1,7),(1,8),(2,4),(2,9),(3,7),(4,5),(5,9),(6,8),(6,9),(7,9)]; let x : List Int := [1,-2,-1,1,0,0,-1,-3,-1,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (26 : Int) ∧ d - a = (38 : Int) ∧ bh 3 = (138 : Int) := by
  decide +kernel
