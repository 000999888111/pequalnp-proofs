import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13384 :
    let edges : List (Nat × Nat) := [(0,2),(0,4),(0,5),(0,6),(0,7),(0,9),(1,2),(1,4),(1,7),(1,8),(1,9),(2,3),(2,4),(2,7),(2,8),(2,9),(3,5),(3,9),(4,7),(5,7),(5,8),(6,8),(6,9),(8,9)]; let x : List Int := [3,3,2,-2,3,3,0,2,-1,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (140 : Int) ∧ d - a = (150 : Int) ∧ bh 4 = (600 : Int) := by
  decide +kernel
