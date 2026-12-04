import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13777 :
    let edges : List (Nat × Nat) := [(0,3),(0,7),(1,4),(1,7),(2,3),(2,4),(2,7),(2,8),(2,9),(3,5),(3,6),(4,6),(5,6),(6,9)]; let x : List Int := [1,3,-2,1,2,-2,2,-1,-3,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (10 : Int) ∧ d - a = (100 : Int) ∧ bh 2 = (228 : Int) := by
  decide +kernel
