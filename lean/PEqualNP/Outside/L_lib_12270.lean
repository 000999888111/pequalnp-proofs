import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12270 :
    let edges : List (Nat × Nat) := [(0,2),(0,3),(0,5),(0,8),(1,2),(1,4),(1,5),(1,6),(1,7),(1,8),(2,3),(2,5),(2,7),(2,8),(3,4),(3,6),(3,7),(3,8),(4,5),(4,8),(5,6),(5,7),(5,8),(6,7),(6,8),(7,8)]; let x : List Int := [3,-3,2,2,-3,3,-2,-3,-3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (6 : Int) ∧ d - a = (377 : Int) ∧ bh 2 = (569 : Int) := by
  decide +kernel
