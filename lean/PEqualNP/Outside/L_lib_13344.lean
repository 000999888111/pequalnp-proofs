import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13344 :
    let edges : List (Nat × Nat) := [(0,2),(0,3),(0,4),(0,8),(0,9),(1,2),(1,6),(1,8),(2,4),(2,6),(2,7),(2,8),(3,8),(3,9),(4,8),(5,6),(5,8),(5,9),(6,8),(7,9)]; let x : List Int := [-2,-1,0,0,-1,-3,-3,-1,-2,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (32 : Int) ∧ d - a = (123 : Int) ∧ bh 4 = (597 : Int) := by
  decide +kernel
