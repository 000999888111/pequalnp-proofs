import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13827 :
    let edges : List (Nat × Nat) := [(0,5),(0,6),(0,7),(1,2),(1,4),(1,7),(2,5),(2,7),(2,8),(3,7),(4,7),(7,8)]; let x : List Int := [1,-1,-2,3,0,3,2,0,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (2 : Int) ∧ d - a = (51 : Int) ∧ bh 4 = (465 : Int) := by
  decide +kernel
