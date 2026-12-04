import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13034 :
    let edges : List (Nat × Nat) := [(0,4),(0,7),(1,7),(2,4),(2,5),(3,4),(3,5),(3,8),(4,5),(4,6),(4,7),(4,8),(6,8),(7,8)]; let x : List Int := [-2,0,-2,0,1,1,2,3,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-36 : Int) ∧ d - a = (122 : Int) ∧ bh 3 = (410 : Int) := by
  decide +kernel
