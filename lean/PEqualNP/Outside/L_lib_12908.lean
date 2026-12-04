import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12908 :
    let edges : List (Nat × Nat) := [(0,2),(0,5),(0,6),(0,7),(1,6),(1,7),(2,3),(2,4),(2,6),(2,7),(3,6),(3,7),(4,5),(4,7),(5,7)]; let x : List Int := [0,3,-3,-3,-2,2,-2,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (34 : Int) ∧ d - a = (96 : Int) ∧ bh 4 = (579 : Int) := by
  decide +kernel
