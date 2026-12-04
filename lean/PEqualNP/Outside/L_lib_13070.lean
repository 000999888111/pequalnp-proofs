import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13070 :
    let edges : List (Nat × Nat) := [(0,1),(0,3),(0,5),(0,6),(1,2),(1,7),(2,3),(2,4),(2,6),(3,4),(4,6),(6,7)]; let x : List Int := [-3,-2,1,0,-2,-3,3,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (2 : Int) ∧ d - a = (115 : Int) ∧ bh 3 = (431 : Int) := by
  decide +kernel
