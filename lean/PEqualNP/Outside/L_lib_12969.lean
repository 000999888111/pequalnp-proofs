import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12969 :
    let edges : List (Nat × Nat) := [(0,2),(0,3),(0,4),(0,6),(0,9),(1,3),(1,5),(1,7),(1,8),(2,5),(2,6),(3,4),(3,5),(3,6),(3,7),(4,5),(5,8),(6,9),(7,9),(8,9)]; let x : List Int := [0,2,-2,-3,-3,-3,2,3,-3,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (18 : Int) ∧ d - a = (210 : Int) ∧ bh 3 = (638 : Int) := by
  decide +kernel
