import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12297 :
    let edges : List (Nat × Nat) := [(0,2),(0,3),(0,4),(1,4),(2,3),(2,6),(2,9),(3,4),(3,5),(4,6),(4,8),(4,9),(5,6),(5,8),(6,9),(7,8),(7,9)]; let x : List Int := [-1,-1,3,2,2,-2,2,0,2,-3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-36 : Int) ∧ d - a = (192 : Int) ∧ bh 4 = (900 : Int) := by
  decide +kernel
