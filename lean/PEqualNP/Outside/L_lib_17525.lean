import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17525 :
    let edges : List (Nat × Nat) := [(0,6),(0,7),(0,8),(1,4),(1,5),(1,8),(2,3),(2,7),(2,8),(4,5),(6,7),(6,8)]; let x : List Int := [3,-1,-3,-2,-1,2,-2,2,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-32 : Int) ∧ d - a = (163 : Int) ∧ bh 2 = (330 : Int) := by
  decide +kernel
