import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12205 :
    let edges : List (Nat × Nat) := [(0,2),(0,3),(0,9),(1,2),(1,3),(1,6),(2,3),(2,5),(3,8),(4,5),(4,6),(4,7),(6,9),(7,8),(7,9),(8,9)]; let x : List Int := [1,-3,-1,2,0,1,2,-3,-3,-3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (2 : Int) ∧ d - a = (152 : Int) ∧ bh 4 = (851 : Int) := by
  decide +kernel
