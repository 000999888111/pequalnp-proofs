import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12294 :
    let edges : List (Nat × Nat) := [(0,1),(0,6),(1,2),(1,3),(2,9),(3,4),(3,7),(5,8),(7,9),(8,9)]; let x : List Int := [1,2,3,-2,-1,-1,-2,-3,-3,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (14 : Int) ∧ d - a = (84 : Int) ∧ bh 4 = (732 : Int) := by
  decide +kernel
