import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13395 :
    let edges : List (Nat × Nat) := [(0,2),(0,4),(0,6),(0,7),(1,2),(1,3),(1,5),(1,8),(1,9),(2,4),(2,8),(3,4),(3,5),(3,6),(3,7),(4,5),(4,9),(5,7),(5,8),(6,7),(6,8),(7,9)]; let x : List Int := [-2,-2,-1,0,0,3,0,1,-2,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-6 : Int) ∧ d - a = (124 : Int) ∧ bh 2 = (211 : Int) := by
  decide +kernel
