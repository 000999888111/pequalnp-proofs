import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13079 :
    let edges : List (Nat × Nat) := [(0,2),(0,6),(1,3),(1,5),(1,7),(1,8),(2,3),(2,4),(3,5),(3,6),(3,7),(4,6),(4,8),(6,8),(7,8)]; let x : List Int := [1,1,-3,-2,-3,-1,-3,-3,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (36 : Int) ∧ d - a = (113 : Int) ∧ bh 4 = (665 : Int) := by
  decide +kernel
