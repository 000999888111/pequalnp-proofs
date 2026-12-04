import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13050 :
    let edges : List (Nat × Nat) := [(0,3),(0,4),(0,6),(0,7),(1,2),(1,4),(1,7),(1,8),(1,9),(2,3),(2,7),(3,4),(3,6),(3,7),(4,5),(4,6),(4,8),(6,9),(8,9)]; let x : List Int := [-1,0,-3,2,0,-3,-1,0,3,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-10 : Int) ∧ d - a = (113 : Int) ∧ bh 4 = (698 : Int) := by
  decide +kernel
