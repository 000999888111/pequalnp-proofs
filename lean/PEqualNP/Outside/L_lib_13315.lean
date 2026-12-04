import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13315 :
    let edges : List (Nat × Nat) := [(0,3),(0,4),(0,6),(0,8),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(2,5),(2,6),(2,7),(3,8),(4,5),(4,7),(4,8),(4,9),(5,8),(6,8),(7,9),(8,9)]; let x : List Int := [-1,-2,-1,2,2,-3,-1,0,-1,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (4 : Int) ∧ d - a = (106 : Int) ∧ bh 3 = (298 : Int) := by
  decide +kernel
