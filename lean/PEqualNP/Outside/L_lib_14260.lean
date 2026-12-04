import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14260 :
    let edges : List (Nat × Nat) := [(0,2),(0,5),(0,9),(1,4),(1,5),(1,6),(1,9),(2,4),(2,5),(2,6),(2,9),(3,4),(3,5),(3,7),(4,5),(4,6),(4,8),(4,9),(5,6),(5,8),(7,8),(8,9)]; let x : List Int := [1,-1,-1,-1,3,3,-1,-1,-3,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-46 : Int) ∧ d - a = (249 : Int) ∧ bh 4 = (942 : Int) := by
  decide +kernel
