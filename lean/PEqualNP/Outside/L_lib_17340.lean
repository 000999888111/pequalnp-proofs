import PEqualNP.Defs

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_17340 :
    let edges : List (Nat × Nat) := [(0,1),(0,6),(0,7),(1,5),(2,3),(2,4),(2,6),(2,7),(2,8),(3,4),(3,8),(4,5),(5,6),(7,8)]; let x : List Int := [2,2,-2,1,0,-2,0,1,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-4 : Int) ∧ d - a = (65 : Int) ∧ bh 2 = (126 : Int) := by
  decide +kernel
