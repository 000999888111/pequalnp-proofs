import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17562 :
    let edges : List (Nat × Nat) := [(0,2),(0,4),(1,6),(2,7),(3,4),(3,6),(3,8),(4,6),(4,7),(5,6),(5,7),(5,8),(7,8)]; let x : List Int := [-2,-1,3,-2,1,-1,2,-1,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-30 : Int) ∧ d - a = (99 : Int) ∧ bh 3 = (367 : Int) := by
  decide +kernel
