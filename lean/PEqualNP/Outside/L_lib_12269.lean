import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12269 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,4),(0,5),(0,7),(0,8),(0,9),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(2,3),(2,5),(2,6),(2,8),(2,9),(3,4),(3,6),(3,8),(3,9),(4,7),(4,9),(5,6),(5,7),(5,8),(5,9),(6,7),(6,8),(6,9),(7,8),(7,9),(8,9)]; let x : List Int := [-3,0,-3,1,-3,-1,0,1,-2,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (42 : Int) ∧ d - a = (172 : Int) ∧ bh 4 = (556 : Int) := by
  decide +kernel
