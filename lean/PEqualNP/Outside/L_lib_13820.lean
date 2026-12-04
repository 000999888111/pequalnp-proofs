import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13820 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,4),(0,7),(0,8),(0,9),(1,2),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(2,3),(2,4),(2,5),(2,6),(2,7),(3,4),(3,5),(3,6),(3,7),(4,6),(4,8),(4,9),(5,6),(6,7),(8,9)]; let x : List Int := [3,-2,-3,3,2,0,3,1,2,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-4 : Int) ∧ d - a = (323 : Int) ∧ bh 4 = (1085 : Int) := by
  decide +kernel
