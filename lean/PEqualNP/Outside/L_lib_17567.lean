import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17567 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,4),(0,7),(0,8),(1,2),(1,3),(1,5),(1,8),(1,9),(2,4),(2,5),(2,6),(2,8),(3,7),(3,8),(3,9),(4,6),(4,7),(5,6),(5,7),(5,9),(6,7)]; let x : List Int := [3,-2,-2,2,-1,-2,3,1,-3,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-24 : Int) ∧ d - a = (247 : Int) ∧ bh 4 = (994 : Int) := by
  decide +kernel
