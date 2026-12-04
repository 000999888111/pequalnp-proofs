import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14134 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,8),(1,4),(1,5),(1,6),(1,8),(1,9),(2,3),(2,6),(2,7),(2,9),(4,5),(4,8),(5,6),(5,7),(5,9),(6,8),(6,9),(7,8)]; let x : List Int := [2,-1,-2,-1,-1,-1,-3,-2,-3,-3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (82 : Int) ∧ d - a = (131 : Int) ∧ bh 4 = (530 : Int) := by
  decide +kernel
