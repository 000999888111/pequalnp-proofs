import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13427 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,4),(0,6),(0,7),(0,8),(1,2),(1,3),(1,5),(2,3),(2,5),(2,7),(3,6),(3,8),(4,5),(4,6),(4,7),(4,8),(5,6),(6,8)]; let x : List Int := [-2,-2,3,1,2,0,0,1,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-16 : Int) ∧ d - a = (149 : Int) ∧ bh 2 = (246 : Int) := by
  decide +kernel
