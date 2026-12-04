import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13347 :
    let edges : List (Nat × Nat) := [(0,1),(0,3),(0,4),(0,6),(0,8),(1,2),(1,3),(1,4),(1,5),(1,7),(1,8),(2,3),(2,5),(2,6),(2,9),(3,5),(3,6),(3,7),(3,8),(4,6),(4,7),(4,8),(4,9),(5,6),(5,7),(5,9),(6,7),(6,8),(6,9),(7,9)]; let x : List Int := [3,-3,-2,-1,-3,-1,-3,-1,1,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (2 : Int) ∧ d - a = (296 : Int) ∧ bh 2 = (438 : Int) := by
  decide +kernel
