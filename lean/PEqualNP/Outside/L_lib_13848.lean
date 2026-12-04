import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13848 :
    let edges : List (Nat × Nat) := [(0,2),(0,5),(0,7),(0,8),(1,2),(1,4),(1,5),(2,4),(2,6),(2,7),(2,9),(3,4),(4,6),(5,6),(5,7),(7,9)]; let x : List Int := [1,-3,0,1,-2,-2,3,-2,1,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-10 : Int) ∧ d - a = (126 : Int) ∧ bh 3 = (442 : Int) := by
  decide +kernel
