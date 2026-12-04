import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13809 :
    let edges : List (Nat × Nat) := [(0,1),(0,3),(0,7),(1,3),(1,5),(1,6),(1,7),(1,8),(2,8),(3,4),(3,6),(3,7),(3,8),(4,6),(4,8)]; let x : List Int := [-2,-3,0,-1,-2,3,-3,-1,-3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (92 : Int) ∧ d - a = (67 : Int) ∧ bh 2 = (113 : Int) := by
  decide +kernel
