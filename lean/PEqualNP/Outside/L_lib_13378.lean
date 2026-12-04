import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13378 :
    let edges : List (Nat × Nat) := [(0,2),(0,6),(1,2),(1,3),(1,4),(1,7),(2,3),(2,5),(3,4),(3,5),(3,7),(3,8),(4,6),(4,8),(5,6),(5,8),(6,7),(7,8)]; let x : List Int := [3,0,1,2,-1,-3,1,-1,-3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-2 : Int) ∧ d - a = (132 : Int) ∧ bh 2 = (239 : Int) := by
  decide +kernel
