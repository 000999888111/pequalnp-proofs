import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13869 :
    let edges : List (Nat × Nat) := [(0,2),(0,6),(0,7),(1,2),(1,3),(1,8),(2,3),(2,4),(2,8),(2,9),(3,4),(3,8),(5,6),(5,8),(6,7),(6,9)]; let x : List Int := [0,-2,-2,3,3,2,0,1,2,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-10 : Int) ∧ d - a = (128 : Int) ∧ bh 2 = (246 : Int) := by
  decide +kernel
