import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13705 :
    let edges : List (Nat × Nat) := [(0,6),(0,7),(1,3),(1,6),(1,7),(1,9),(2,3),(2,6),(3,7),(3,8),(4,5),(5,6),(5,9),(6,8),(7,9)]; let x : List Int := [2,1,2,3,1,3,-1,1,-1,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-4 : Int) ∧ d - a = (111 : Int) ∧ bh 4 = (648 : Int) := by
  decide +kernel
