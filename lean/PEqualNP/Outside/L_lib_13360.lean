import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13360 :
    let edges : List (Nat × Nat) := [(0,5),(1,8),(2,3),(2,4),(2,5),(2,6),(3,5),(3,6),(4,7),(4,8),(5,6)]; let x : List Int := [3,3,1,-2,1,2,0,-3,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (24 : Int) ∧ d - a = (56 : Int) ∧ bh 3 = (376 : Int) := by
  decide +kernel
