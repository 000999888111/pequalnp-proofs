import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17574 :
    let edges : List (Nat × Nat) := [(0,2),(0,4),(0,5),(0,6),(0,7),(0,8),(1,3),(1,4),(1,5),(1,8),(2,5),(2,8),(3,4),(3,5),(3,6),(3,7),(4,6),(4,7),(4,8),(5,7),(6,7),(6,8),(7,8)]; let x : List Int := [2,-1,3,-2,3,0,1,-3,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (22 : Int) ∧ d - a = (220 : Int) ∧ bh 3 = (544 : Int) := by
  decide +kernel
