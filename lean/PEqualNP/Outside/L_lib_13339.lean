import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13339 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,4),(0,6),(0,8),(1,2),(1,7),(1,9),(2,6),(2,8),(3,7),(4,6),(4,8),(5,8),(5,9)]; let x : List Int := [-2,1,-3,3,3,-1,-3,2,-3,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (24 : Int) ∧ d - a = (176 : Int) ∧ bh 4 = (1064 : Int) := by
  decide +kernel
