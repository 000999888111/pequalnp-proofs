import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13376 :
    let edges : List (Nat × Nat) := [(0,1),(0,3),(0,5),(0,6),(0,7),(1,2),(1,3),(1,6),(1,7),(2,3),(2,8),(3,4),(3,5),(3,6),(4,5),(4,6),(4,7),(4,8),(5,6),(5,8),(6,7),(6,8)]; let x : List Int := [3,1,0,0,-1,-2,2,-1,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-6 : Int) ∧ d - a = (117 : Int) ∧ bh 3 = (297 : Int) := by
  decide +kernel
