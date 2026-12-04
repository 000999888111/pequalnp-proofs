import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13448 :
    let edges : List (Nat × Nat) := [(0,1),(0,4),(0,5),(0,7),(1,2),(1,4),(1,6),(1,7),(2,3),(2,4),(2,7),(3,5),(4,5),(4,7),(5,6),(5,7)]; let x : List Int := [1,2,0,1,3,-3,-1,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-6 : Int) ∧ d - a = (124 : Int) ∧ bh 3 = (336 : Int) := by
  decide +kernel
