import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13368 :
    let edges : List (Nat × Nat) := [(0,1),(0,3),(0,4),(0,6),(0,9),(1,3),(1,4),(1,8),(1,9),(2,6),(2,8),(2,9),(3,7),(4,5),(4,7),(5,6),(5,7),(5,8),(5,9),(6,8),(7,8),(8,9)]; let x : List Int := [0,3,-2,1,-1,-1,-3,-2,0,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (24 : Int) ∧ d - a = (117 : Int) ∧ bh 3 = (333 : Int) := by
  decide +kernel
