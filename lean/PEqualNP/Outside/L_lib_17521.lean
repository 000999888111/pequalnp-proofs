import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17521 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,5),(0,7),(0,8),(0,9),(1,2),(1,4),(1,7),(1,9),(2,4),(2,7),(2,8),(3,5),(3,6),(3,9),(4,6),(5,9),(7,9),(8,9)]; let x : List Int := [0,-2,0,-3,-3,-2,-1,0,3,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (28 : Int) ∧ d - a = (93 : Int) ∧ bh 4 = (564 : Int) := by
  decide +kernel
