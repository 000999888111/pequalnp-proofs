import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13793 :
    let edges : List (Nat × Nat) := [(0,2),(0,7),(1,3),(1,4),(1,5),(2,4),(2,5),(3,4),(3,5),(3,6),(4,6),(4,7),(4,8),(5,6),(5,7),(5,8),(6,7),(6,8),(7,8)]; let x : List Int := [-2,3,-3,3,-1,-3,-1,-3,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (2 : Int) ∧ d - a = (242 : Int) ∧ bh 4 = (1136 : Int) := by
  decide +kernel
