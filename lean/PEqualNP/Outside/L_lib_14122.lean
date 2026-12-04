import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14122 :
    let edges : List (Nat × Nat) := [(0,2),(0,4),(0,5),(0,6),(0,8),(0,9),(1,5),(1,8),(2,3),(2,4),(2,6),(2,9),(3,4),(3,5),(4,6),(4,7),(5,6),(6,7),(6,8),(7,8),(7,9)]; let x : List Int := [-2,-1,-3,3,1,2,-3,-3,2,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-38 : Int) ∧ d - a = (266 : Int) ∧ bh 3 = (750 : Int) := by
  decide +kernel
