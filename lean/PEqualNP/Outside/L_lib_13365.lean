import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13365 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(0,9),(1,3),(1,4),(1,7),(2,3),(2,5),(2,6),(2,8),(2,9),(3,4),(3,5),(3,6),(3,9),(4,5),(5,6),(5,8),(5,9),(6,9),(7,8),(7,9)]; let x : List Int := [-1,-2,1,3,-1,-3,2,0,1,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-20 : Int) ∧ d - a = (225 : Int) ∧ bh 2 = (347 : Int) := by
  decide +kernel
