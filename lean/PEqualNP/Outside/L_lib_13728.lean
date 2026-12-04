import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13728 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,8),(0,9),(1,2),(1,3),(1,5),(1,6),(1,8),(2,3),(2,4),(2,7),(2,8),(3,4),(3,7),(3,8),(4,5),(4,6),(4,8),(5,7),(6,8),(6,9),(7,9)]; let x : List Int := [3,-1,-2,3,-2,-3,0,-2,-1,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-6 : Int) ∧ d - a = (213 : Int) ∧ bh 3 = (625 : Int) := by
  decide +kernel
