import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13391 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,5),(0,7),(1,2),(1,3),(2,3),(4,5),(4,7),(6,7)]; let x : List Int := [1,3,3,0,-1,-2,1,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (36 : Int) ∧ d - a = (60 : Int) ∧ bh 2 = (126 : Int) := by
  decide +kernel
