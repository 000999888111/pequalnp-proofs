import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13833 :
    let edges : List (Nat × Nat) := [(0,4),(0,8),(1,2),(1,4),(1,9),(2,5),(2,6),(2,7),(2,8),(2,9),(3,6),(3,8),(4,7),(4,8),(5,9),(6,9)]; let x : List Int := [-1,-1,-1,3,2,1,0,-3,-1,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-24 : Int) ∧ d - a = (109 : Int) ∧ bh 3 = (405 : Int) := by
  decide +kernel
