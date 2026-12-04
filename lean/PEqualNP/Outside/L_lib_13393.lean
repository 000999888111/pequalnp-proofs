import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13393 :
    let edges : List (Nat × Nat) := [(0,2),(0,5),(0,6),(0,7),(1,5),(1,9),(2,3),(2,7),(3,6),(3,8),(4,8),(5,7),(5,9),(6,7),(7,8),(8,9)]; let x : List Int := [-3,-3,1,-3,0,-1,0,1,-3,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (34 : Int) ∧ d - a = (107 : Int) ∧ bh 3 = (383 : Int) := by
  decide +kernel
