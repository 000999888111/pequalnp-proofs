import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13004 :
    let edges : List (Nat × Nat) := [(0,2),(0,7),(0,9),(1,5),(1,8),(2,6),(2,7),(2,8),(2,9),(3,5),(3,6),(3,7),(3,8),(3,9),(4,6),(4,8),(5,8),(5,9),(6,7),(6,9),(7,9)]; let x : List Int := [3,-3,2,1,-3,-3,2,2,-2,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (94 : Int) ∧ d - a = (96 : Int) ∧ bh 3 = (340 : Int) := by
  decide +kernel
