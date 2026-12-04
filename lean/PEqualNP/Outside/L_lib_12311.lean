import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12311 :
    let edges : List (Nat × Nat) := [(0,2),(0,4),(0,5),(0,6),(0,8),(1,3),(2,3),(2,6),(3,6),(3,7),(3,8),(4,5),(4,6),(4,7),(5,6)]; let x : List Int := [-3,-2,-2,-3,-3,1,-3,-2,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (114 : Int) ∧ d - a = (86 : Int) ∧ bh 3 = (258 : Int) := by
  decide +kernel
