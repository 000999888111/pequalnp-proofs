import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12288 :
    let edges : List (Nat × Nat) := [(0,2),(0,6),(0,7),(1,3),(1,4),(1,6),(2,4),(3,8),(4,6),(4,8),(5,6),(5,7),(6,7),(6,8),(7,8)]; let x : List Int := [0,-1,-3,-2,0,3,0,2,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (16 : Int) ∧ d - a = (63 : Int) ∧ bh 2 = (140 : Int) := by
  decide +kernel
