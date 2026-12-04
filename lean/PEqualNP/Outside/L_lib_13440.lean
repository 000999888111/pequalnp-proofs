import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13440 :
    let edges : List (Nat × Nat) := [(0,1),(0,3),(0,5),(0,8),(1,4),(1,8),(2,5),(2,9),(3,4),(4,6),(4,7),(4,8),(5,6),(5,8),(6,8),(7,8),(7,9)]; let x : List Int := [1,2,1,2,3,0,-3,1,0,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (24 : Int) ∧ d - a = (79 : Int) ∧ bh 2 = (145 : Int) := by
  decide +kernel
