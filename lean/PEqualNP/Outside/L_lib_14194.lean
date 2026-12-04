import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14194 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,9),(1,8),(1,9),(2,5),(2,6),(2,8),(3,8),(4,6),(4,7)]; let x : List Int := [0,-2,-2,-1,2,1,-1,2,-2,-3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (36 : Int) ∧ d - a = (38 : Int) ∧ bh 3 = (222 : Int) := by
  decide +kernel
