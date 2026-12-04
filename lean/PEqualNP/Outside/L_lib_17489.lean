import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17489 :
    let edges : List (Nat × Nat) := [(0,1),(0,7),(0,8),(1,4),(1,6),(1,7),(1,9),(2,3),(2,5),(2,6),(2,7),(2,9),(3,7),(3,8),(3,9),(4,5),(4,8),(4,9),(5,7),(5,8),(6,8),(7,8)]; let x : List Int := [1,-2,-2,2,-1,0,2,3,-3,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-78 : Int) ∧ d - a = (265 : Int) ∧ bh 4 = (1054 : Int) := by
  decide +kernel
