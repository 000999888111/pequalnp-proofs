import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12965 :
    let edges : List (Nat × Nat) := [(0,8),(1,2),(1,3),(1,6),(1,7),(1,9),(2,3),(2,6),(3,4),(3,5),(3,6),(3,9),(4,6),(4,7),(4,9),(5,9),(7,8)]; let x : List Int := [3,-2,1,0,0,-1,2,3,0,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-8 : Int) ∧ d - a = (101 : Int) ∧ bh 3 = (373 : Int) := by
  decide +kernel
