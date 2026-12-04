import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13850 :
    let edges : List (Nat × Nat) := [(0,1),(0,3),(0,8),(1,5),(1,6),(1,8),(2,3),(2,4),(2,5),(2,7),(2,8),(3,4),(3,5),(3,7),(4,5),(4,6),(4,8),(5,7),(5,8),(6,7)]; let x : List Int := [1,0,1,-3,3,-2,0,0,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-34 : Int) ∧ d - a = (161 : Int) ∧ bh 3 = (429 : Int) := by
  decide +kernel
