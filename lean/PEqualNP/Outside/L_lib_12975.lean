import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12975 :
    let edges : List (Nat × Nat) := [(0,4),(0,8),(1,4),(1,5),(1,6),(1,9),(2,4),(2,6),(2,7),(2,8),(2,9),(3,4),(3,5),(3,7),(3,8),(3,9),(4,8),(6,7)]; let x : List Int := [-2,2,3,-1,3,2,2,-2,-3,-3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-22 : Int) ∧ d - a = (236 : Int) ∧ bh 4 = (1157 : Int) := by
  decide +kernel
