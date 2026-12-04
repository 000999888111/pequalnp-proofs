import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12161 :
    let edges : List (Nat × Nat) := [(0,1),(0,3),(0,4),(0,6),(1,3),(1,5),(1,6),(2,4),(2,5),(2,6),(2,7),(3,4),(4,6),(5,6),(6,7)]; let x : List Int := [-3,-3,2,-3,-1,-1,-1,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (78 : Int) ∧ d - a = (52 : Int) ∧ bh 3 = (176 : Int) := by
  decide +kernel
