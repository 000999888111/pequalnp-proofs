import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17425 :
    let edges : List (Nat × Nat) := [(0,2),(0,6),(0,8),(1,2),(1,6),(1,7),(2,3),(2,5),(3,4),(3,5),(3,7),(3,8),(4,7),(5,6)]; let x : List Int := [2,0,3,3,3,-2,2,2,-3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (18 : Int) ∧ d - a = (147 : Int) ∧ bh 4 = (873 : Int) := by
  decide +kernel
