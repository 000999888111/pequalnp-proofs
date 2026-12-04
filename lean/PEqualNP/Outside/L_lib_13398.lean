import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13398 :
    let edges : List (Nat × Nat) := [(0,1),(0,6),(1,3),(1,4),(1,5),(1,8),(2,5),(3,6),(3,9),(4,5),(4,8),(4,9),(5,6),(5,9),(6,7),(6,9),(7,8)]; let x : List Int := [-3,-3,-1,2,3,0,-1,-3,3,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-22 : Int) ∧ d - a = (184 : Int) ∧ bh 2 = (359 : Int) := by
  decide +kernel
