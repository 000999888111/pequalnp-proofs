import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14121 :
    let edges : List (Nat × Nat) := [(0,6),(0,7),(0,9),(1,3),(1,5),(2,5),(2,6),(2,7),(2,8),(2,9),(3,4),(3,8),(3,9),(4,5),(5,8),(7,9),(8,9)]; let x : List Int := [0,2,2,-2,-1,2,-3,2,2,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (20 : Int) ∧ d - a = (93 : Int) ∧ bh 2 = (178 : Int) := by
  decide +kernel
