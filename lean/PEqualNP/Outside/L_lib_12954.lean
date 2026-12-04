import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12954 :
    let edges : List (Nat × Nat) := [(0,2),(0,6),(0,7),(0,9),(1,6),(1,8),(2,4),(2,7),(3,4),(3,7),(3,8),(5,7),(5,8),(6,7),(6,8),(6,9),(8,9)]; let x : List Int := [0,3,0,-3,2,2,2,0,-1,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-8 : Int) ∧ d - a = (94 : Int) ∧ bh 2 = (195 : Int) := by
  decide +kernel
