import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14118 :
    let edges : List (Nat × Nat) := [(0,3),(0,5),(0,6),(0,8),(1,2),(1,4),(1,6),(1,7),(2,4),(2,5),(2,6),(2,7),(3,4),(3,5),(3,8),(4,5),(5,6),(5,7),(6,7),(6,8)]; let x : List Int := [-3,0,-2,1,-2,3,1,1,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-44 : Int) ∧ d - a = (211 : Int) ∧ bh 2 = (369 : Int) := by
  decide +kernel
