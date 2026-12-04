import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13796 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,4),(0,7),(1,3),(1,5),(1,6),(1,7),(2,3),(2,4),(2,5),(2,6),(2,8),(3,6),(4,7),(4,8),(5,6),(5,7),(6,7),(7,8)]; let x : List Int := [2,-1,-1,0,3,-1,-1,-1,-3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-2 : Int) ∧ d - a = (107 : Int) ∧ bh 4 = (518 : Int) := by
  decide +kernel
