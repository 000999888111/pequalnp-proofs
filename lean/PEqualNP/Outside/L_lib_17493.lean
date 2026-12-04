import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17493 :
    let edges : List (Nat × Nat) := [(0,4),(0,5),(0,7),(0,9),(1,5),(1,8),(2,3),(2,4),(3,8),(3,9),(4,6),(5,8),(6,9)]; let x : List Int := [-3,-1,2,0,-1,-1,2,-3,1,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (22 : Int) ∧ d - a = (53 : Int) ∧ bh 4 = (452 : Int) := by
  decide +kernel
