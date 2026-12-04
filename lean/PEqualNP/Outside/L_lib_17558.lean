import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17558 :
    let edges : List (Nat × Nat) := [(0,2),(0,4),(0,7),(0,8),(1,2),(1,3),(1,4),(1,7),(2,3),(2,4),(2,5),(2,7),(2,8),(3,4),(3,6),(4,7),(4,8),(5,8)]; let x : List Int := [-2,3,3,-3,-2,1,1,-1,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-38 : Int) ∧ d - a = (224 : Int) ∧ bh 2 = (379 : Int) := by
  decide +kernel
