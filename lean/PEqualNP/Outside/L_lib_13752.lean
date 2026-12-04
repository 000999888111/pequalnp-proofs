import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13752 :
    let edges : List (Nat × Nat) := [(0,2),(0,3),(0,6),(0,7),(0,9),(1,2),(1,5),(1,7),(2,3),(2,5),(2,6),(2,7),(3,7),(4,5),(4,7),(4,8),(4,9),(5,7),(6,9),(7,9)]; let x : List Int := [2,-1,0,-2,2,1,1,2,0,-3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-36 : Int) ∧ d - a = (158 : Int) ∧ bh 2 = (278 : Int) := by
  decide +kernel
