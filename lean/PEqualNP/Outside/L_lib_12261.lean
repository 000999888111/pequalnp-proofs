import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12261 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,4),(2,4),(2,7),(3,5),(3,7),(4,9),(5,6),(5,8),(6,7),(6,8)]; let x : List Int := [2,1,-3,3,-2,1,0,-3,1,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (12 : Int) ∧ d - a = (104 : Int) ∧ bh 4 = (653 : Int) := by
  decide +kernel
