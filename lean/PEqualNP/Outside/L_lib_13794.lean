import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13794 :
    let edges : List (Nat × Nat) := [(0,1),(0,4),(0,5),(0,6),(0,8),(1,4),(1,6),(1,8),(2,5),(2,6),(2,9),(3,7),(3,8),(4,8),(5,7),(5,9),(8,9)]; let x : List Int := [-3,1,1,-1,-2,-3,-2,2,-2,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-2 : Int) ∧ d - a = (171 : Int) ∧ bh 3 = (543 : Int) := by
  decide +kernel
