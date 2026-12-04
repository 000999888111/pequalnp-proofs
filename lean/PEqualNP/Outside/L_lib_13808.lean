import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13808 :
    let edges : List (Nat × Nat) := [(0,2),(0,5),(1,2),(1,5),(1,6),(1,7),(2,3),(2,5),(2,6),(4,5),(4,6),(4,8),(5,7),(5,8)]; let x : List Int := [-1,-1,-2,-3,-2,-3,-2,-3,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (80 : Int) ∧ d - a = (59 : Int) ∧ bh 3 = (259 : Int) := by
  decide +kernel
