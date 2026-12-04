import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13332 :
    let edges : List (Nat × Nat) := [(0,1),(0,4),(0,5),(1,2),(1,5),(1,8),(2,4),(2,5),(2,6),(2,7),(3,7),(3,8),(4,5),(4,6),(5,6)]; let x : List Int := [-2,2,3,1,2,-3,0,3,-3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-16 : Int) ∧ d - a = (188 : Int) ∧ bh 3 = (612 : Int) := by
  decide +kernel
