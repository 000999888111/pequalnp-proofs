import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12318 :
    let edges : List (Nat × Nat) := [(0,2),(0,3),(0,5),(0,7),(1,6),(1,7),(2,4),(2,5),(2,7),(3,4)]; let x : List Int := [3,0,3,1,-2,-3,0,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-28 : Int) ∧ d - a = (128 : Int) ∧ bh 2 = (252 : Int) := by
  decide +kernel
