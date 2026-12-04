import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13825 :
    let edges : List (Nat × Nat) := [(0,3),(0,6),(0,7),(0,8),(0,9),(1,2),(1,3),(1,8),(2,3),(3,5),(3,8),(3,9),(4,5),(4,6),(4,7),(6,7),(7,9),(8,9)]; let x : List Int := [-1,-1,0,2,-1,2,0,-2,0,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (0 : Int) ∧ d - a = (75 : Int) ∧ bh 2 = (132 : Int) := by
  decide +kernel
