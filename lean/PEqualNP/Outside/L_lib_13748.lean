import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13748 :
    let edges : List (Nat × Nat) := [(0,2),(0,3),(0,6),(1,3),(1,6),(2,3),(2,5),(2,6),(2,8),(3,5),(3,8),(3,9),(4,8),(5,6),(5,7),(5,9)]; let x : List Int := [-3,-3,1,-2,3,0,-3,0,1,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (52 : Int) ∧ d - a = (72 : Int) ∧ bh 2 = (149 : Int) := by
  decide +kernel
