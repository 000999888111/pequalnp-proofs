import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13840 :
    let edges : List (Nat × Nat) := [(0,1),(1,5),(1,6),(2,6),(2,7),(3,5),(3,8),(4,6),(4,8),(5,6),(5,8)]; let x : List Int := [-1,-1,3,-2,-3,-1,-2,2,-3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (64 : Int) ∧ d - a = (35 : Int) ∧ bh 2 = (97 : Int) := by
  decide +kernel
