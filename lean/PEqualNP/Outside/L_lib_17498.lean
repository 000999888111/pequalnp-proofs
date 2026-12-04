import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17498 :
    let edges : List (Nat × Nat) := [(0,2),(0,3),(0,6),(0,8),(1,2),(1,3),(1,4),(1,6),(1,7),(1,8),(2,5),(2,6),(2,7),(2,8),(2,9),(3,4),(3,6),(3,7),(4,5),(4,6),(4,9),(5,6),(5,9),(6,7),(6,8)]; let x : List Int := [-1,-2,-1,0,-2,-2,3,2,-1,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-20 : Int) ∧ d - a = (183 : Int) ∧ bh 2 = (287 : Int) := by
  decide +kernel
