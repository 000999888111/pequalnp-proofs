import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14136 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,4),(0,8),(1,3),(1,4),(2,3),(2,5),(2,9),(3,4),(3,7),(3,8),(3,9),(4,7),(4,8),(5,6),(5,9),(6,8),(8,9)]; let x : List Int := [0,-3,3,1,0,-3,-2,-2,2,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (4 : Int) ∧ d - a = (165 : Int) ∧ bh 3 = (549 : Int) := by
  decide +kernel
