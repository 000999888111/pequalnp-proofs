import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14280 :
    let edges : List (Nat × Nat) := [(0,3),(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,8),(2,3),(2,4),(2,6),(2,8),(3,4),(3,6),(3,7),(3,8),(4,8),(5,7),(6,8),(6,9),(7,8),(7,9)]; let x : List Int := [1,3,-2,2,0,0,1,3,-2,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-28 : Int) ∧ d - a = (199 : Int) ∧ bh 3 = (543 : Int) := by
  decide +kernel
