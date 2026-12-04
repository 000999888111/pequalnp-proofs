import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13389 :
    let edges : List (Nat × Nat) := [(0,2),(0,3),(0,4),(0,7),(1,5),(1,6),(1,7),(2,3),(2,5),(2,7),(2,8),(3,6),(4,5),(5,8),(6,7),(6,8)]; let x : List Int := [0,1,-1,2,1,2,3,-3,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (24 : Int) ∧ d - a = (113 : Int) ∧ bh 2 = (203 : Int) := by
  decide +kernel
