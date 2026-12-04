import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13720 :
    let edges : List (Nat × Nat) := [(0,2),(0,3),(0,4),(0,6),(0,8),(1,2),(1,3),(1,4),(1,5),(1,7),(1,8),(2,3),(3,4),(4,6),(4,7),(4,8),(5,6),(5,8)]; let x : List Int := [1,1,0,-2,0,-2,2,2,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-12 : Int) ∧ d - a = (71 : Int) ∧ bh 3 = (239 : Int) := by
  decide +kernel
