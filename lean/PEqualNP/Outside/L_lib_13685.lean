import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13685 :
    let edges : List (Nat × Nat) := [(0,7),(1,2),(1,4),(1,5),(2,3),(2,7),(3,4),(4,5),(4,6),(5,6)]; let x : List Int := [1,2,1,-1,0,-2,1,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-14 : Int) ∧ d - a = (48 : Int) ∧ bh 4 = (285 : Int) := by
  decide +kernel
