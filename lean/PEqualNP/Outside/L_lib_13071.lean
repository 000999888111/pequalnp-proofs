import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13071 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,5),(0,7),(1,5),(1,6),(1,7),(2,3),(2,5),(2,6),(3,4),(3,7),(4,5),(4,6),(4,7),(5,6),(5,7),(6,8),(7,8)]; let x : List Int := [0,1,3,-2,1,-3,-1,3,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-76 : Int) ∧ d - a = (253 : Int) ∧ bh 4 = (1051 : Int) := by
  decide +kernel
