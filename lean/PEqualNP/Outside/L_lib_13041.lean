import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13041 :
    let edges : List (Nat × Nat) := [(0,5),(0,6),(0,7),(0,8),(1,3),(2,5),(3,4),(3,5),(4,7),(5,6),(6,7)]; let x : List Int := [0,-2,1,0,-1,-2,3,3,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-4 : Int) ∧ d - a = (90 : Int) ∧ bh 2 = (205 : Int) := by
  decide +kernel
