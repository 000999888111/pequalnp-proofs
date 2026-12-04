import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12192 :
    let edges : List (Nat × Nat) := [(0,1),(0,3),(0,6),(0,8),(0,9),(1,4),(1,5),(1,6),(1,7),(1,8),(2,3),(2,4),(2,5),(2,6),(2,8),(2,9),(3,4),(3,5),(3,6),(3,7),(3,8),(4,6),(4,7),(4,8),(5,8),(6,8),(6,9),(7,9),(8,9)]; let x : List Int := [-1,-1,-3,-3,2,-1,-2,-3,-1,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (86 : Int) ∧ d - a = (147 : Int) ∧ bh 4 = (489 : Int) := by
  decide +kernel
