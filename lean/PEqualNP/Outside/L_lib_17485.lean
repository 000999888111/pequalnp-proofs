import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17485 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,4),(0,5),(0,6),(1,3),(1,7),(1,8),(2,6),(3,4),(3,5),(3,6),(3,7),(4,7),(6,7)]; let x : List Int := [0,1,-1,1,3,-1,1,3,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (46 : Int) ∧ d - a = (38 : Int) ∧ bh 3 = (162 : Int) := by
  decide +kernel
