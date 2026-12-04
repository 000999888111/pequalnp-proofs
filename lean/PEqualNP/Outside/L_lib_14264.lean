import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14264 :
    let edges : List (Nat × Nat) := [(0,3),(1,5),(1,7),(1,9),(2,3),(2,5),(2,8),(3,6),(3,8),(3,9),(4,5),(4,8),(5,8),(5,9),(7,9)]; let x : List Int := [1,1,2,1,-3,2,-2,2,0,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (30 : Int) ∧ d - a = (57 : Int) ∧ bh 2 = (123 : Int) := by
  decide +kernel
