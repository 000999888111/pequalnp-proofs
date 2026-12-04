import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13295 :
    let edges : List (Nat × Nat) := [(0,2),(0,4),(0,6),(0,7),(0,9),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,7),(2,8),(3,4),(3,5),(3,7),(3,9),(4,5),(4,7),(4,8),(4,9),(5,7),(5,8),(5,9),(6,9),(8,9)]; let x : List Int := [-2,-3,2,-2,1,-2,2,1,2,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-16 : Int) ∧ d - a = (205 : Int) ∧ bh 2 = (338 : Int) := by
  decide +kernel
