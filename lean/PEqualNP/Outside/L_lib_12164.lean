import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12164 :
    let edges : List (Nat × Nat) := [(0,4),(0,5),(0,7),(1,6),(2,3),(2,4),(2,5),(2,6),(3,4),(3,6),(3,7),(4,7),(4,8),(5,6),(7,8)]; let x : List Int := [1,2,1,3,0,-2,2,1,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (26 : Int) ∧ d - a = (61 : Int) ∧ bh 3 = (233 : Int) := by
  decide +kernel
