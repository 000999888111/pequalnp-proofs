import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13357 :
    let edges : List (Nat × Nat) := [(0,3),(0,6),(0,8),(0,9),(1,4),(2,5),(2,8),(4,5),(6,7),(7,9),(8,9)]; let x : List Int := [3,-3,0,3,-3,2,0,-2,-2,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (12 : Int) ∧ d - a = (88 : Int) ∧ bh 3 = (448 : Int) := by
  decide +kernel
