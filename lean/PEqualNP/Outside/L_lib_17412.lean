import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17412 :
    let edges : List (Nat × Nat) := [(0,4),(0,7),(1,4),(1,6),(1,7),(1,8),(2,3),(2,5),(2,6),(2,7),(2,8),(3,4),(3,7),(4,6),(4,7),(5,8),(6,8)]; let x : List Int := [0,1,-3,-1,-3,-2,-1,-3,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (74 : Int) ∧ d - a = (84 : Int) ∧ bh 3 = (216 : Int) := by
  decide +kernel
