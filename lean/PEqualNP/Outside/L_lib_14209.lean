import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14209 :
    let edges : List (Nat × Nat) := [(0,3),(0,4),(0,6),(0,8),(1,4),(1,6),(1,7),(2,6),(2,7),(3,5),(3,6),(3,8),(5,7),(5,8),(6,7),(6,8),(7,8)]; let x : List Int := [3,-1,-2,3,1,1,-1,-3,-3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (22 : Int) ∧ d - a = (162 : Int) ∧ bh 2 = (272 : Int) := by
  decide +kernel
