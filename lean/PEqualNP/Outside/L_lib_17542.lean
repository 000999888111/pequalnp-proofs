import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17542 :
    let edges : List (Nat × Nat) := [(0,3),(0,4),(0,5),(0,6),(0,7),(0,9),(1,2),(1,3),(1,4),(1,8),(2,3),(2,4),(2,7),(2,8),(3,5),(3,8),(4,5),(4,8),(5,6),(5,8),(5,9),(6,7),(6,8),(6,9),(7,9)]; let x : List Int := [-2,-1,0,3,-2,-3,-3,2,3,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-26 : Int) ∧ d - a = (288 : Int) ∧ bh 4 = (1101 : Int) := by
  decide +kernel
