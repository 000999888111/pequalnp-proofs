import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12968 :
    let edges : List (Nat × Nat) := [(0,1),(0,4),(0,5),(1,3),(1,4),(1,7),(1,8),(2,4),(2,5),(2,6),(2,7),(3,5),(4,5),(4,6),(4,8),(5,7),(5,8),(6,8),(7,8)]; let x : List Int := [3,-1,2,-3,3,3,3,-3,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (50 : Int) ∧ d - a = (192 : Int) ∧ bh 4 = (942 : Int) := by
  decide +kernel
