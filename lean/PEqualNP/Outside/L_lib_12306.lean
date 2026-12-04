import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12306 :
    let edges : List (Nat × Nat) := [(0,1),(0,8),(1,4),(1,5),(1,8),(2,6),(3,5),(3,8),(4,7),(5,6),(7,8)]; let x : List Int := [1,1,1,0,-2,-1,2,-1,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (6 : Int) ∧ d - a = (58 : Int) ∧ bh 4 = (370 : Int) := by
  decide +kernel
