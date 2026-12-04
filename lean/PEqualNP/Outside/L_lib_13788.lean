import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13788 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,4),(0,6),(0,7),(1,2),(1,3),(1,5),(1,6),(1,7),(2,4),(2,6),(2,7),(3,5),(3,6),(4,6),(6,7),(6,8),(7,8)]; let x : List Int := [2,2,1,-3,2,1,0,2,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (42 : Int) ∧ d - a = (76 : Int) ∧ bh 2 = (127 : Int) := by
  decide +kernel
