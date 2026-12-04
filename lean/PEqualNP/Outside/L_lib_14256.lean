import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14256 :
    let edges : List (Nat × Nat) := [(0,1),(0,6),(0,7),(1,2),(1,3),(1,5),(1,6),(2,3),(2,5),(2,6),(3,4),(3,7),(4,6),(5,6)]; let x : List Int := [1,0,2,0,-1,0,-3,-3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-18 : Int) ∧ d - a = (102 : Int) ∧ bh 3 = (330 : Int) := by
  decide +kernel
