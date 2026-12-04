import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17501 :
    let edges : List (Nat × Nat) := [(0,2),(0,6),(0,8),(1,2),(1,3),(1,4),(1,5),(1,7),(1,8),(1,9),(2,5),(2,6),(2,8),(2,9),(3,5),(3,7),(3,9),(4,5),(4,6),(4,9),(6,7),(6,8),(6,9),(8,9)]; let x : List Int := [2,-2,3,-1,2,3,3,-3,-1,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (62 : Int) ∧ d - a = (228 : Int) ∧ bh 3 = (576 : Int) := by
  decide +kernel
