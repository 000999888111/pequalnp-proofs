import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13771 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,3),(1,5),(1,7),(2,3),(3,9),(4,7),(4,8),(4,9),(5,8),(6,8),(6,9),(8,9)]; let x : List Int := [-2,1,2,-2,-1,3,1,-1,-3,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-50 : Int) ∧ d - a = (178 : Int) ∧ bh 2 = (333 : Int) := by
  decide +kernel
