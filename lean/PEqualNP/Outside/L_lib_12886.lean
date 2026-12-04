import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12886 :
    let edges : List (Nat × Nat) := [(0,2),(0,8),(1,2),(1,4),(1,5),(1,6),(1,8),(2,6),(2,7),(2,9),(3,5),(3,8),(3,9),(4,7),(5,9),(6,8),(6,9),(7,9),(8,9)]; let x : List Int := [1,2,-2,0,2,0,-1,-2,2,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (4 : Int) ∧ d - a = (82 : Int) ∧ bh 4 = (400 : Int) := by
  decide +kernel
