import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13733 :
    let edges : List (Nat × Nat) := [(0,2),(0,7),(1,4),(1,5),(3,7),(4,6),(5,6),(5,7)]; let x : List Int := [3,3,-2,-2,2,-2,-2,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-16 : Int) ∧ d - a = (100 : Int) ∧ bh 4 = (778 : Int) := by
  decide +kernel
