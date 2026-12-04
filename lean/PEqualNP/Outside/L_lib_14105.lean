import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14105 :
    let edges : List (Nat × Nat) := [(0,2),(0,3),(0,8),(1,2),(1,6),(1,8),(2,3),(2,4),(2,6),(3,5),(4,5),(4,7),(4,8),(7,8),(7,9)]; let x : List Int := [-3,-1,-2,1,-1,-1,1,3,0,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (16 : Int) ∧ d - a = (81 : Int) ∧ bh 4 = (573 : Int) := by
  decide +kernel
