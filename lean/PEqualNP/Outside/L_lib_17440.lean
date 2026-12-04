import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17440 :
    let edges : List (Nat × Nat) := [(0,2),(0,4),(0,5),(1,4),(1,7),(2,3),(2,6)]; let x : List Int := [2,0,0,0,0,2,-2,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (8 : Int) ∧ d - a = (21 : Int) ∧ bh 2 = (76 : Int) := by
  decide +kernel
