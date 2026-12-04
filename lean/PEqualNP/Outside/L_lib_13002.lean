import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13002 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,6),(0,7),(0,9),(1,4),(1,6),(2,3),(2,8),(3,6),(4,6),(4,7),(4,8),(5,6),(5,8),(6,7),(7,9)]; let x : List Int := [2,2,2,3,-1,-1,-1,3,1,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (46 : Int) ∧ d - a = (88 : Int) ∧ bh 3 = (300 : Int) := by
  decide +kernel
