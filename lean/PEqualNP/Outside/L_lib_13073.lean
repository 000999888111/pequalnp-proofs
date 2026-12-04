import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13073 :
    let edges : List (Nat × Nat) := [(0,1),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(2,8),(3,8),(3,9),(4,9),(5,8),(6,7),(6,8),(6,9),(7,9)]; let x : List Int := [-1,2,-3,2,3,2,-3,-2,3,-3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-18 : Int) ∧ d - a = (268 : Int) ∧ bh 2 = (472 : Int) := by
  decide +kernel
