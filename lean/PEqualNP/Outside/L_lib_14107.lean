import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14107 :
    let edges : List (Nat × Nat) := [(0,2),(0,3),(0,5),(0,7),(0,8),(1,2),(1,3),(1,4),(1,6),(1,7),(1,8),(2,3),(2,4),(2,5),(2,6),(2,8),(3,4),(3,5),(3,6),(4,5),(4,7),(5,6),(5,8),(6,7),(6,8)]; let x : List Int := [3,3,0,0,0,-1,1,2,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (26 : Int) ∧ d - a = (101 : Int) ∧ bh 3 = (241 : Int) := by
  decide +kernel
