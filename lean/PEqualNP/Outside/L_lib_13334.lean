import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13334 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,5),(0,7),(1,8),(2,5),(2,7),(2,8),(3,8),(4,6),(5,9),(6,7),(7,8),(8,9)]; let x : List Int := [-2,-3,0,2,3,-3,-1,0,-3,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (12 : Int) ∧ d - a = (111 : Int) ∧ bh 3 = (455 : Int) := by
  decide +kernel
