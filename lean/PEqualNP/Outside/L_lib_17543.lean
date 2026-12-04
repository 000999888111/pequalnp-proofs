import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17543 :
    let edges : List (Nat × Nat) := [(0,2),(0,4),(0,7),(0,8),(1,2),(1,4),(1,5),(1,8),(2,3),(2,5),(2,8),(3,9),(4,7),(5,7),(6,7),(6,9),(7,9),(8,9)]; let x : List Int := [3,-3,1,-2,3,0,2,2,-3,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (24 : Int) ∧ d - a = (156 : Int) ∧ bh 3 = (508 : Int) := by
  decide +kernel
