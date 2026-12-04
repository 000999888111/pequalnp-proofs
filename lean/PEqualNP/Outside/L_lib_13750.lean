import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13750 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,6),(0,9),(1,2),(1,4),(1,5),(1,7),(1,8),(2,3),(2,5),(2,7),(2,9),(3,5),(3,9),(5,7),(5,9),(6,7),(7,8),(8,9)]; let x : List Int := [2,0,-3,1,-3,3,1,0,2,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-2 : Int) ∧ d - a = (168 : Int) ∧ bh 4 = (789 : Int) := by
  decide +kernel
