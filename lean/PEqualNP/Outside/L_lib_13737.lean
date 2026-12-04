import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13737 :
    let edges : List (Nat × Nat) := [(0,2),(0,4),(0,5),(0,9),(1,6),(1,7),(2,3),(2,7),(2,9),(3,5),(3,7),(4,6),(5,9),(6,9),(7,8),(7,9)]; let x : List Int := [2,0,2,3,3,2,0,2,3,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (68 : Int) ∧ d - a = (55 : Int) ∧ bh 4 = (511 : Int) := by
  decide +kernel
