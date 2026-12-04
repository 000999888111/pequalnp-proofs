import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17427 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,6),(0,8),(1,3),(1,4),(1,6),(1,8),(2,4),(2,6),(2,8),(3,4),(3,6),(3,7),(4,6),(4,7),(5,8)]; let x : List Int := [1,3,-2,2,2,-1,-2,3,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (24 : Int) ∧ d - a = (120 : Int) ∧ bh 2 = (207 : Int) := by
  decide +kernel
