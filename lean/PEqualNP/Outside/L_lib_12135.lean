import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12135 :
    let edges : List (Nat × Nat) := [(0,2),(0,4),(0,8),(1,4),(1,7),(2,3),(2,5),(2,6),(2,7),(3,4),(3,6),(3,7),(4,5),(5,6),(5,8)]; let x : List Int := [-2,-1,2,-2,-3,2,0,-3,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (16 : Int) ∧ d - a = (115 : Int) ∧ bh 3 = (371 : Int) := by
  decide +kernel
