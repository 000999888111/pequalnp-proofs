import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12224 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,4),(0,7),(1,3),(1,4),(1,7),(1,8),(2,6),(2,8),(2,9),(3,6),(3,7),(3,8),(4,5),(4,8),(5,7),(5,8),(5,9),(6,8),(6,9),(8,9)]; let x : List Int := [-2,-1,2,1,3,0,-3,-3,2,-3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-32 : Int) ∧ d - a = (250 : Int) ∧ bh 4 = (1096 : Int) := by
  decide +kernel
