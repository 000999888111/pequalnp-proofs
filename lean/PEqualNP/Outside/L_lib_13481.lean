import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13481 :
    let edges : List (Nat × Nat) := [(0,1),(0,4),(0,5),(0,6),(0,8),(0,9),(1,2),(1,3),(1,4),(1,8),(1,9),(2,4),(2,5),(2,6),(2,7),(2,8),(3,4),(3,5),(3,6),(3,7),(4,5),(4,8),(5,6),(5,9),(6,7),(6,9),(8,9)]; let x : List Int := [-2,-1,-1,-1,2,1,3,3,0,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-26 : Int) ∧ d - a = (183 : Int) ∧ bh 4 = (726 : Int) := by
  decide +kernel
