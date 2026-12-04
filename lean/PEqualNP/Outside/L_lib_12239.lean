import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12239 :
    let edges : List (Nat × Nat) := [(0,4),(0,6),(0,9),(1,6),(1,8),(2,5),(3,5),(3,8),(4,5),(5,7),(6,7)]; let x : List Int := [-1,-2,2,2,2,1,2,0,1,-3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (2 : Int) ∧ d - a = (56 : Int) ∧ bh 2 = (150 : Int) := by
  decide +kernel
