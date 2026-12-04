import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12970 :
    let edges : List (Nat × Nat) := [(0,2),(0,3),(0,5),(0,6),(0,8),(1,2),(1,5),(1,6),(1,8),(1,9),(2,3),(2,5),(2,7),(2,8),(3,4),(3,5),(3,6),(4,5),(4,9),(6,8),(6,9),(8,9)]; let x : List Int := [-2,3,0,0,2,0,1,-2,-1,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (18 : Int) ∧ d - a = (89 : Int) ∧ bh 2 = (152 : Int) := by
  decide +kernel
