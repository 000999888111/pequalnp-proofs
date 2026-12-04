import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17512 :
    let edges : List (Nat × Nat) := [(0,1),(0,4),(0,5),(0,6),(0,7),(1,2),(1,4),(1,7),(2,4),(3,6),(4,5),(4,7),(5,6),(5,7),(6,7)]; let x : List Int := [-2,-2,3,-2,-2,2,-2,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-20 : Int) ∧ d - a = (135 : Int) ∧ bh 3 = (447 : Int) := by
  decide +kernel
