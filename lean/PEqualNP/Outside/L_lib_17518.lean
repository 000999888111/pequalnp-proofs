import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17518 :
    let edges : List (Nat × Nat) := [(0,3),(0,4),(0,6),(0,9),(1,9),(2,3),(2,7),(3,5),(3,7),(3,8),(3,9),(5,6),(5,7),(6,7),(6,8),(7,8)]; let x : List Int := [-3,-3,-1,2,-1,-2,3,-2,3,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-38 : Int) ∧ d - a = (205 : Int) ∧ bh 2 = (393 : Int) := by
  decide +kernel
