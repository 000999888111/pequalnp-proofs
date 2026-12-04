import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14115 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,4),(0,5),(0,7),(1,4),(1,5),(1,6),(1,7),(1,8),(2,4),(3,5),(3,6),(3,8),(4,6),(5,6),(5,7),(5,8)]; let x : List Int := [1,1,3,0,-2,3,-3,3,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (2 : Int) ∧ d - a = (172 : Int) ∧ bh 3 = (536 : Int) := by
  decide +kernel
