import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12289 :
    let edges : List (Nat × Nat) := [(0,3),(0,6),(0,7),(0,8),(1,2),(1,3),(3,7),(3,8),(4,6),(4,9),(5,7),(5,8),(6,8),(6,9)]; let x : List Int := [2,0,3,-3,3,3,0,2,-3,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-28 : Int) ∧ d - a = (181 : Int) ∧ bh 2 = (380 : Int) := by
  decide +kernel
