import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12282 :
    let edges : List (Nat × Nat) := [(0,1),(0,3),(0,6),(1,2),(1,3),(1,4),(1,5),(1,6),(1,8),(2,3),(2,4),(2,5),(2,6),(3,6),(3,7),(4,5),(4,6),(4,8),(5,7),(5,8)]; let x : List Int := [3,1,0,0,-3,2,2,1,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (0 : Int) ∧ d - a = (133 : Int) ∧ bh 3 = (389 : Int) := by
  decide +kernel
