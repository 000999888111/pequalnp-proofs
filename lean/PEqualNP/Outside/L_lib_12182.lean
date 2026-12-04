import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12182 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,8),(1,4),(1,5),(1,6),(1,8),(1,9),(2,3),(2,5),(3,4),(3,9),(4,5),(4,6),(4,7),(4,8),(5,7),(5,8),(7,8),(8,9)]; let x : List Int := [-3,3,3,-3,3,2,-3,0,3,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-42 : Int) ∧ d - a = (375 : Int) ∧ bh 2 = (621 : Int) := by
  decide +kernel
