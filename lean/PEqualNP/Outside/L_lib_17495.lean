import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17495 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,5),(0,6),(2,5),(3,5),(3,8),(4,5),(4,6),(4,7),(5,8),(6,7),(6,8),(6,9),(8,9)]; let x : List Int := [-2,-3,1,-3,1,2,3,3,-2,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (10 : Int) ∧ d - a = (145 : Int) ∧ bh 2 = (297 : Int) := by
  decide +kernel
