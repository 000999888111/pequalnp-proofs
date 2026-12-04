import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12994 :
    let edges : List (Nat × Nat) := [(0,2),(0,4),(0,5),(0,7),(1,2),(1,3),(1,4),(1,6),(1,7),(2,3),(2,6),(3,4),(3,5),(3,6),(4,6),(5,6),(5,7)]; let x : List Int := [-2,-1,3,2,-1,0,-3,-3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-8 : Int) ∧ d - a = (161 : Int) ∧ bh 3 = (473 : Int) := by
  decide +kernel
