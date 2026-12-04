import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14238 :
    let edges : List (Nat × Nat) := [(0,5),(0,8),(1,8),(2,5),(2,8),(2,9),(3,4),(3,5),(3,8),(4,7),(5,6),(5,9),(6,7),(6,9),(7,9)]; let x : List Int := [-2,1,-2,1,1,1,-2,1,3,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-34 : Int) ∧ d - a = (152 : Int) ∧ bh 2 = (291 : Int) := by
  decide +kernel
