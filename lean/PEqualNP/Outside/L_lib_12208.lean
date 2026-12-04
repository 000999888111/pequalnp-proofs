import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12208 :
    let edges : List (Nat × Nat) := [(0,1),(0,3),(0,5),(0,7),(1,4),(1,5),(1,6),(2,3),(2,4),(2,6),(2,7),(5,7),(6,7),(7,8)]; let x : List Int := [0,-1,2,3,-3,-1,-2,0,-3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (4 : Int) ∧ d - a = (76 : Int) ∧ bh 3 = (364 : Int) := by
  decide +kernel
