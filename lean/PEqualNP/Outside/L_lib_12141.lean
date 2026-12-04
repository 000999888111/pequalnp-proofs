import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12141 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,4),(0,6),(0,8),(1,2),(1,6),(1,8),(2,3),(2,6),(2,8),(3,4),(3,5),(3,7),(3,8),(4,7),(6,8),(7,8)]; let x : List Int := [-3,1,1,-1,-3,-3,-2,0,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (38 : Int) ∧ d - a = (97 : Int) ∧ bh 4 = (553 : Int) := by
  decide +kernel
