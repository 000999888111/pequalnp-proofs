import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13745 :
    let edges : List (Nat × Nat) := [(0,3),(0,4),(1,2),(1,8),(2,5),(3,8),(4,6),(5,7)]; let x : List Int := [2,3,0,-2,0,2,0,3,-3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-2 : Int) ∧ d - a = (71 : Int) ∧ bh 4 = (662 : Int) := by
  decide +kernel
