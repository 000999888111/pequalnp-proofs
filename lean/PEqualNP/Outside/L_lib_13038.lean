import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13038 :
    let edges : List (Nat × Nat) := [(0,1),(0,6),(1,2),(2,3),(2,7),(3,4),(4,5),(4,6),(6,7)]; let x : List Int := [1,1,-3,-1,0,-2,-3,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (8 : Int) ∧ d - a = (58 : Int) ∧ bh 4 = (424 : Int) := by
  decide +kernel
