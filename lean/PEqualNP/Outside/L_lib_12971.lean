import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12971 :
    let edges : List (Nat × Nat) := [(0,6),(1,2),(1,6),(1,7),(1,8),(2,6),(3,4),(3,5),(3,6),(3,8),(4,6),(4,7),(4,8),(6,7),(6,8)]; let x : List Int := [3,-3,1,0,0,3,-3,-2,-3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (48 : Int) ∧ d - a = (119 : Int) ∧ bh 2 = (221 : Int) := by
  decide +kernel
