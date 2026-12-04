import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14255 :
    let edges : List (Nat × Nat) := [(0,4),(0,5),(1,5),(1,8),(2,8),(2,9),(3,5),(4,7),(6,8),(6,9)]; let x : List Int := [1,2,-1,2,0,1,1,2,-2,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (2 : Int) ∧ d - a = (35 : Int) ∧ bh 2 = (93 : Int) := by
  decide +kernel
