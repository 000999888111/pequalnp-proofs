import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17423 :
    let edges : List (Nat × Nat) := [(0,4),(0,6),(1,2),(1,4),(1,5),(1,8),(2,3),(2,9),(3,7),(4,5),(4,7),(5,6),(5,7),(6,9),(8,9)]; let x : List Int := [-2,1,-1,0,3,-1,-3,-3,3,-3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (2 : Int) ∧ d - a = (152 : Int) ∧ bh 3 = (564 : Int) := by
  decide +kernel
