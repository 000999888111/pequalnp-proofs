import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14130 :
    let edges : List (Nat × Nat) := [(0,1),(0,6),(2,6),(3,5),(4,5),(4,6),(5,6),(5,7),(6,7)]; let x : List Int := [2,1,-3,3,-3,3,-3,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (10 : Int) ∧ d - a = (116 : Int) ∧ bh 3 = (496 : Int) := by
  decide +kernel
