import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17331 :
    let edges : List (Nat × Nat) := [(0,3),(0,4),(0,8),(0,9),(1,6),(1,7),(1,8),(2,5),(2,7),(3,9),(4,5),(4,7),(4,8),(5,6),(5,8),(6,7),(7,8),(8,9)]; let x : List Int := [-3,-1,2,-1,-2,0,-3,1,-2,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (60 : Int) ∧ d - a = (73 : Int) ∧ bh 2 = (124 : Int) := by
  decide +kernel
