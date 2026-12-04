import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17491 :
    let edges : List (Nat × Nat) := [(0,2),(0,3),(0,5),(0,6),(0,7),(0,8),(0,9),(1,2),(1,5),(1,6),(1,9),(2,3),(3,5),(3,6),(3,8),(3,9),(4,7),(4,9),(5,7),(5,9),(6,9),(7,9),(8,9)]; let x : List Int := [-2,-3,-1,-3,-3,-3,3,-1,-3,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (74 : Int) ∧ d - a = (177 : Int) ∧ bh 4 = (855 : Int) := by
  decide +kernel
