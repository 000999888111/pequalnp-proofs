import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13371 :
    let edges : List (Nat × Nat) := [(0,2),(0,4),(0,5),(0,6),(0,7),(0,8),(1,2),(1,3),(1,6),(1,8),(1,9),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(3,6),(3,8),(3,9),(4,6),(4,9),(5,6),(6,8),(6,9),(7,9),(8,9)]; let x : List Int := [-2,1,2,2,0,2,3,-1,-3,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (26 : Int) ∧ d - a = (263 : Int) ∧ bh 2 = (372 : Int) := by
  decide +kernel
