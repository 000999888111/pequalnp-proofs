import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14236 :
    let edges : List (Nat × Nat) := [(0,2),(0,8),(1,2),(1,3),(1,4),(1,6),(1,7),(2,6),(2,8),(3,4),(3,5),(3,6),(3,8),(4,5),(5,6),(6,8)]; let x : List Int := [-3,3,-1,2,-1,-1,1,-3,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-14 : Int) ∧ d - a = (125 : Int) ∧ bh 4 = (707 : Int) := by
  decide +kernel
