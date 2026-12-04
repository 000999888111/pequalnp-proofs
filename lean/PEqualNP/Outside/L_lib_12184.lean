import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12184 :
    let edges : List (Nat × Nat) := [(0,1),(0,3),(0,4),(1,2),(1,4),(1,6),(2,5),(2,7),(3,7),(4,5),(5,8),(6,7),(6,8)]; let x : List Int := [3,1,-1,1,3,1,1,2,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (48 : Int) ∧ d - a = (35 : Int) ∧ bh 3 = (163 : Int) := by
  decide +kernel
