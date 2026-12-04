import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17566 :
    let edges : List (Nat × Nat) := [(0,2),(0,8),(1,2),(1,4),(1,6),(1,7),(1,9),(2,4),(2,7),(2,8),(2,9),(3,4),(3,7),(3,9),(4,6),(5,6),(6,8),(6,9),(7,8),(7,9)]; let x : List Int := [-2,3,-3,2,-2,-1,3,1,-2,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (30 : Int) ∧ d - a = (217 : Int) ∧ bh 2 = (349 : Int) := by
  decide +kernel
