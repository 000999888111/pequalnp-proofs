import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14259 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,4),(0,6),(0,7),(1,3),(1,5),(1,6),(2,6),(2,7),(3,8),(4,5),(4,6),(5,6),(6,7),(6,8),(7,8)]; let x : List Int := [0,-3,-2,2,-1,1,-3,-2,-3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (48 : Int) ∧ d - a = (120 : Int) ∧ bh 2 = (195 : Int) := by
  decide +kernel
