import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13065 :
    let edges : List (Nat × Nat) := [(0,4),(0,6),(0,8),(1,2),(1,4),(1,5),(2,3),(2,4),(2,5),(3,6),(3,9),(4,5),(4,7),(4,9),(5,8),(6,8),(7,9)]; let x : List Int := [0,3,-1,-1,-3,1,0,-1,-3,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (2 : Int) ∧ d - a = (131 : Int) ∧ bh 2 = (234 : Int) := by
  decide +kernel
