import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13459 :
    let edges : List (Nat × Nat) := [(0,3),(0,4),(0,5),(0,7),(0,8),(1,2),(1,5),(1,6),(1,7),(2,7),(3,5),(3,6),(3,7),(4,5),(4,7),(4,8),(5,6),(5,7),(7,8)]; let x : List Int := [0,-2,3,0,3,-3,3,0,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-60 : Int) ∧ d - a = (223 : Int) ∧ bh 4 = (1063 : Int) := by
  decide +kernel
