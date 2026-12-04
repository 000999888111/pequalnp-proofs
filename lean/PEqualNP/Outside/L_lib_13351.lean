import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13351 :
    let edges : List (Nat × Nat) := [(0,3),(0,6),(0,8),(1,5),(1,7),(1,8),(2,4),(2,5),(2,9),(3,6),(4,6),(5,8),(7,9),(8,9)]; let x : List Int := [3,-3,3,-2,0,-1,-2,-3,-1,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (6 : Int) ∧ d - a = (123 : Int) ∧ bh 3 = (487 : Int) := by
  decide +kernel
