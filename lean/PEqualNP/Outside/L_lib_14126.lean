import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14126 :
    let edges : List (Nat × Nat) := [(0,1),(0,3),(0,7),(1,3),(1,4),(2,8),(3,5),(3,7),(3,9),(4,6),(5,6),(7,8),(7,9)]; let x : List Int := [1,-3,-3,2,0,-1,0,2,-3,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (16 : Int) ∧ d - a = (87 : Int) ∧ bh 2 = (194 : Int) := by
  decide +kernel
