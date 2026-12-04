import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12296 :
    let edges : List (Nat × Nat) := [(0,2),(0,7),(0,8),(1,2),(2,4),(2,8),(2,9),(3,4),(3,6),(3,7),(4,5),(4,6),(5,7),(7,8),(7,9)]; let x : List Int := [-3,2,0,0,3,2,-3,-2,-3,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (16 : Int) ∧ d - a = (142 : Int) ∧ bh 4 = (949 : Int) := by
  decide +kernel
