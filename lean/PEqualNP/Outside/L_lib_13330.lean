import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13330 :
    let edges : List (Nat × Nat) := [(0,5),(0,6),(1,3),(1,4),(1,5),(1,8),(1,9),(2,4),(2,5),(2,8),(3,6),(3,7),(3,9),(4,5),(4,8),(4,9),(6,7),(6,9),(7,9),(8,9)]; let x : List Int := [3,-1,1,1,1,-2,-3,-3,-3,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-68 : Int) ∧ d - a = (242 : Int) ∧ bh 2 = (454 : Int) := by
  decide +kernel
