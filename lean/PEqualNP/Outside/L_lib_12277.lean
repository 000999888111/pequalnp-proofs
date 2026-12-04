import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12277 :
    let edges : List (Nat × Nat) := [(0,5),(0,7),(1,4),(1,5),(1,7),(1,8),(2,4),(2,5),(2,6),(2,7),(3,5),(3,6),(3,8),(4,5),(4,6),(4,8),(5,6),(5,7),(5,8)]; let x : List Int := [3,2,-3,1,2,-1,-2,2,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-22 : Int) ∧ d - a = (171 : Int) ∧ bh 3 = (535 : Int) := by
  decide +kernel
