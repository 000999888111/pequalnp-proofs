import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12253 :
    let edges : List (Nat × Nat) := [(0,1),(0,4),(0,6),(0,8),(1,2),(1,4),(1,5),(1,6),(1,7),(2,3),(2,5),(2,6),(2,7),(3,4),(3,7),(3,8),(5,8),(6,7),(6,8)]; let x : List Int := [1,2,2,-1,1,0,-1,-1,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-2 : Int) ∧ d - a = (66 : Int) ∧ bh 4 = (267 : Int) := by
  decide +kernel
