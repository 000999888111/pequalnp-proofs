import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13056 :
    let edges : List (Nat × Nat) := [(0,4),(1,2),(1,4),(1,6),(1,8),(2,3),(2,4),(2,5),(2,8),(3,4),(3,6),(3,7),(4,6),(4,8),(4,9),(5,7),(5,8),(5,9),(6,8),(6,9),(7,9),(8,9)]; let x : List Int := [-3,-1,1,0,3,2,-2,0,0,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-36 : Int) ∧ d - a = (173 : Int) ∧ bh 3 = (501 : Int) := by
  decide +kernel
