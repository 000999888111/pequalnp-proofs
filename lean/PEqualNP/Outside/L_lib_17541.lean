import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17541 :
    let edges : List (Nat × Nat) := [(0,3),(0,9),(1,5),(1,7),(2,3),(3,6),(3,8),(4,6),(5,8),(6,9),(7,9)]; let x : List Int := [0,3,0,0,3,0,-2,1,-3,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-4 : Int) ∧ d - a = (66 : Int) ∧ bh 2 = (169 : Int) := by
  decide +kernel
