import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17546 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,6),(1,2),(1,4),(1,8),(2,5),(3,7),(3,8),(5,8),(6,8)]; let x : List Int := [1,3,-1,-1,3,-3,-3,-3,-3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (46 : Int) ∧ d - a = (88 : Int) ∧ bh 2 = (213 : Int) := by
  decide +kernel
