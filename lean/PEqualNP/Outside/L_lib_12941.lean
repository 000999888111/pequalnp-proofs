import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12941 :
    let edges : List (Nat × Nat) := [(0,1),(0,5),(1,6),(2,3),(2,4),(2,7),(2,8),(3,6),(3,7),(4,5),(4,6),(4,7),(5,6),(5,8),(6,7),(7,8)]; let x : List Int := [-1,-1,-3,3,2,0,1,-2,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-12 : Int) ∧ d - a = (132 : Int) ∧ bh 3 = (420 : Int) := by
  decide +kernel
