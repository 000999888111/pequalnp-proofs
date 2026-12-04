import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14200 :
    let edges : List (Nat × Nat) := [(0,1),(0,4),(0,5),(0,6),(0,7),(1,2),(1,4),(1,6),(1,7),(2,3),(2,4),(2,7),(2,8),(3,5),(3,9),(4,5),(4,6),(5,8),(5,9),(6,8),(7,8),(7,9),(8,9)]; let x : List Int := [2,-2,1,3,-3,3,-2,2,3,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-4 : Int) ∧ d - a = (263 : Int) ∧ bh 3 = (727 : Int) := by
  decide +kernel
