import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12910 :
    let edges : List (Nat × Nat) := [(0,2),(0,7),(0,9),(1,2),(1,5),(1,8),(1,9),(2,3),(2,4),(2,5),(2,6),(2,9),(3,4),(3,5),(3,7),(3,8),(3,9),(4,5),(4,6),(4,7),(4,8),(6,8),(6,9),(7,8),(7,9),(8,9)]; let x : List Int := [3,2,-1,-1,-1,2,3,-1,2,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (14 : Int) ∧ d - a = (157 : Int) ∧ bh 3 = (433 : Int) := by
  decide +kernel
