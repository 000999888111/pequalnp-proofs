import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17438 :
    let edges : List (Nat × Nat) := [(0,2),(0,6),(0,7),(0,8),(1,2),(1,4),(1,6),(1,7),(2,6),(3,4),(3,5),(4,7),(4,8),(5,6),(5,7),(6,8)]; let x : List Int := [-2,1,-1,0,0,0,0,1,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-12 : Int) ∧ d - a = (66 : Int) ∧ bh 2 = (126 : Int) := by
  decide +kernel
