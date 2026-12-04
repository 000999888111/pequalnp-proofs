import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13349 :
    let edges : List (Nat × Nat) := [(0,1),(0,3),(0,7),(0,8),(1,4),(1,8),(2,3),(2,4),(2,5),(2,7),(2,8),(3,4),(3,7),(5,6),(5,7),(6,7)]; let x : List Int := [-2,-3,-2,-3,0,-1,0,-3,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (60 : Int) ∧ d - a = (99 : Int) ∧ bh 4 = (519 : Int) := by
  decide +kernel
