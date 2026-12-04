import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12302 :
    let edges : List (Nat × Nat) := [(0,6),(0,8),(1,7),(1,9),(2,5),(2,8),(3,6),(3,7),(4,5),(4,6),(4,8),(6,7)]; let x : List Int := [0,0,-3,3,2,-3,0,-1,-1,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (2 : Int) ∧ d - a = (74 : Int) ∧ bh 4 = (623 : Int) := by
  decide +kernel
