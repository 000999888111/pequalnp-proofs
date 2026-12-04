import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12942 :
    let edges : List (Nat × Nat) := [(0,5),(0,8),(1,4),(2,4),(2,9),(3,5),(3,7),(3,8),(4,6),(4,9),(5,7),(5,8),(7,8),(7,9),(8,9)]; let x : List Int := [2,3,-1,-3,0,2,-2,-1,-2,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-2 : Int) ∧ d - a = (92 : Int) ∧ bh 3 = (384 : Int) := by
  decide +kernel
