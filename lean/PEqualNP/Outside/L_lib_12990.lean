import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12990 :
    let edges : List (Nat × Nat) := [(0,2),(0,6),(0,7),(1,4),(1,5),(1,6),(1,8),(2,3),(2,4),(2,5),(2,8),(3,5),(3,7),(3,8),(3,9),(4,9),(5,7),(6,8),(7,8),(7,9),(8,9)]; let x : List Int := [0,-3,-2,-3,-3,-3,2,-3,0,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (78 : Int) ∧ d - a = (159 : Int) ∧ bh 3 = (459 : Int) := by
  decide +kernel
