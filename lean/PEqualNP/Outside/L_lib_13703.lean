import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13703 :
    let edges : List (Nat × Nat) := [(0,1),(0,5),(0,6),(0,9),(1,2),(1,3),(1,4),(1,5),(2,3),(3,4),(3,6),(3,7),(3,8),(3,9),(4,5),(4,6),(4,7),(4,8),(5,7),(5,8),(5,9),(6,7),(6,8),(6,9),(7,8),(8,9)]; let x : List Int := [-1,-2,-1,-2,-3,-3,1,2,-2,-3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (102 : Int) ∧ d - a = (155 : Int) ∧ bh 3 = (319 : Int) := by
  decide +kernel
