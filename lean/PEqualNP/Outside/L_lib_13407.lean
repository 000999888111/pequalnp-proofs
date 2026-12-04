import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13407 :
    let edges : List (Nat × Nat) := [(0,5),(0,6),(1,8),(2,3),(2,7),(3,8),(4,7),(6,8)]; let x : List Int := [3,2,0,-1,3,-1,-2,-3,-3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-30 : Int) ∧ d - a = (117 : Int) ∧ bh 3 = (545 : Int) := by
  decide +kernel
