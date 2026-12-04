import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12173 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,7),(0,8),(0,9),(1,5),(1,8),(1,9),(2,7),(3,5),(3,7),(3,9),(4,6),(4,7),(5,6),(5,7),(5,9),(6,8)]; let x : List Int := [1,-2,-3,0,-1,0,-1,1,-1,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-10 : Int) ∧ d - a = (63 : Int) ∧ bh 4 = (363 : Int) := by
  decide +kernel
