import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13021 :
    let edges : List (Nat × Nat) := [(0,1),(0,6),(0,8),(1,4),(1,6),(1,8),(2,3),(2,6),(3,6),(3,7),(3,8),(4,5),(4,8),(5,6),(5,7),(6,7)]; let x : List Int := [1,-1,1,0,-3,3,-3,-1,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-50 : Int) ∧ d - a = (186 : Int) ∧ bh 2 = (341 : Int) := by
  decide +kernel
