import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17528 :
    let edges : List (Nat × Nat) := [(0,5),(0,7),(0,8),(0,9),(1,4),(1,6),(1,8),(1,9),(2,3),(2,5),(2,6),(2,7),(2,8),(2,9),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(4,8),(4,9),(5,6),(5,7),(5,8),(5,9),(6,7),(6,8),(7,8),(7,9)]; let x : List Int := [1,1,-2,1,-3,0,0,2,-1,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-16 : Int) ∧ d - a = (169 : Int) ∧ bh 3 = (401 : Int) := by
  decide +kernel
