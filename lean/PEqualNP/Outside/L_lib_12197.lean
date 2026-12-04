import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12197 :
    let edges : List (Nat × Nat) := [(0,3),(1,6),(2,5),(2,7),(3,4),(3,5),(3,8),(4,6),(4,7),(6,8),(7,8)]; let x : List Int := [0,3,-2,-1,2,3,3,-2,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (8 : Int) ∧ d - a = (85 : Int) ∧ bh 3 = (397 : Int) := by
  decide +kernel
