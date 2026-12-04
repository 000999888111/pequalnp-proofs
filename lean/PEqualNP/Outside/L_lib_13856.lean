import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13856 :
    let edges : List (Nat × Nat) := [(0,1),(0,3),(0,4),(0,6),(0,9),(1,2),(1,5),(1,9),(2,3),(2,4),(2,5),(2,8),(3,4),(3,5),(3,7),(3,8),(3,9),(4,5),(4,8),(4,9),(5,7),(5,8),(6,7),(6,8),(6,9),(7,8)]; let x : List Int := [-3,1,3,0,2,3,-2,2,0,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (56 : Int) ∧ d - a = (153 : Int) ∧ bh 2 = (220 : Int) := by
  decide +kernel
