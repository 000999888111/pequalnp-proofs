import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17468 :
    let edges : List (Nat × Nat) := [(0,1),(0,7),(0,8),(1,4),(1,6),(1,7),(2,5),(2,6),(2,8),(3,5),(3,7),(4,5),(4,8),(5,6),(6,7)]; let x : List Int := [0,-2,-3,-3,1,2,-1,2,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-50 : Int) ∧ d - a = (162 : Int) ∧ bh 3 = (550 : Int) := by
  decide +kernel
