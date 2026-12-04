import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12930 :
    let edges : List (Nat × Nat) := [(0,3),(0,4),(0,6),(0,7),(1,2),(1,7),(2,3),(2,4),(2,6),(3,4),(3,6),(4,5),(4,7),(5,6)]; let x : List Int := [2,2,3,1,1,2,3,-3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (56 : Int) ∧ d - a = (84 : Int) ∧ bh 3 = (300 : Int) := by
  decide +kernel
