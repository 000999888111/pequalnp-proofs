import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12249 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,4),(0,7),(0,8),(1,6),(1,7),(1,9),(2,4),(2,7),(2,8),(2,9),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(4,5),(4,7),(4,8),(5,6),(5,7),(5,8),(5,9),(6,8),(6,9),(8,9)]; let x : List Int := [-3,3,-2,2,-1,2,1,0,0,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-6 : Int) ∧ d - a = (190 : Int) ∧ bh 4 = (748 : Int) := by
  decide +kernel
