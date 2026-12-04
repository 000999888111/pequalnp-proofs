import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17347 :
    let edges : List (Nat × Nat) := [(0,1),(0,5),(0,6),(1,2),(1,5),(1,6),(2,3),(2,5),(3,4),(5,6),(5,7),(6,7)]; let x : List Int := [3,-3,1,-3,-3,1,1,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-4 : Int) ∧ d - a = (108 : Int) ∧ bh 2 = (232 : Int) := by
  decide +kernel
