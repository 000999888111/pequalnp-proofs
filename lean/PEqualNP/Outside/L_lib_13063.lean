import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13063 :
    let edges : List (Nat × Nat) := [(0,3),(1,4),(1,6),(2,7),(3,6),(3,8),(4,7),(4,8),(5,7),(5,8)]; let x : List Int := [3,-3,-2,1,-3,2,0,1,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (18 : Int) ∧ d - a = (57 : Int) ∧ bh 4 = (573 : Int) := by
  decide +kernel
