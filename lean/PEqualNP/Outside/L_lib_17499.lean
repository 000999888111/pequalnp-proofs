import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17499 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,6),(0,7),(1,6),(1,7),(1,8),(2,3),(2,6),(3,6),(4,8),(5,6),(5,7),(5,8)]; let x : List Int := [1,0,3,-3,2,-2,3,2,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-28 : Int) ∧ d - a = (172 : Int) ∧ bh 2 = (332 : Int) := by
  decide +kernel
