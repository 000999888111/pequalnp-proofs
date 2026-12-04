import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13875 :
    let edges : List (Nat × Nat) := [(0,3),(0,6),(0,7),(0,8),(0,9),(1,5),(1,7),(1,8),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(3,5),(3,7),(3,8),(3,9),(4,7),(4,9),(5,6),(5,7),(5,9),(6,9),(7,8)]; let x : List Int := [3,0,-3,0,3,1,3,-3,0,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (18 : Int) ∧ d - a = (258 : Int) ∧ bh 3 = (662 : Int) := by
  decide +kernel
