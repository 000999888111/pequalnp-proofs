import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13462 :
    let edges : List (Nat × Nat) := [(0,2),(0,3),(0,4),(0,5),(0,7),(0,8),(1,3),(1,5),(1,6),(1,9),(2,3),(2,4),(2,5),(2,7),(2,8),(2,9),(3,4),(3,5),(3,6),(3,9),(4,5),(4,7),(4,9),(5,6),(5,8),(5,9),(6,8),(7,9)]; let x : List Int := [1,2,1,3,1,-2,-3,-2,3,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-44 : Int) ∧ d - a = (262 : Int) ∧ bh 4 = (1024 : Int) := by
  decide +kernel
