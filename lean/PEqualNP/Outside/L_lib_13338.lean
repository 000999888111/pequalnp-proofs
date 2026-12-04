import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13338 :
    let edges : List (Nat × Nat) := [(0,1),(0,3),(0,6),(0,8),(1,5),(1,7),(2,3),(2,6),(3,7),(4,7),(5,8),(6,8),(7,8)]; let x : List Int := [0,-3,1,0,-3,-1,-3,-1,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (12 : Int) ∧ d - a = (59 : Int) ∧ bh 2 = (137 : Int) := by
  decide +kernel
