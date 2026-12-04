import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13746 :
    let edges : List (Nat × Nat) := [(0,2),(0,8),(0,9),(1,5),(1,7),(1,9),(2,3),(2,4),(2,6),(2,7),(3,4),(3,5),(3,6),(3,7),(3,9),(4,5),(4,9),(5,9),(6,7),(6,9),(7,9)]; let x : List Int := [1,0,1,0,-3,-3,-1,-2,3,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (50 : Int) ∧ d - a = (91 : Int) ∧ bh 2 = (155 : Int) := by
  decide +kernel
