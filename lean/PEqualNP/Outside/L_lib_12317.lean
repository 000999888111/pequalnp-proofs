import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12317 :
    let edges : List (Nat × Nat) := [(0,9),(1,5),(1,8),(1,9),(2,4),(2,8),(2,9),(3,5),(3,7),(3,8),(4,9),(5,6),(6,7),(6,8),(6,9),(7,9),(8,9)]; let x : List Int := [1,-2,1,-2,-3,-3,0,0,-3,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (60 : Int) ∧ d - a = (86 : Int) ∧ bh 2 = (149 : Int) := by
  decide +kernel
