import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14214 :
    let edges : List (Nat × Nat) := [(0,1),(0,4),(1,6),(2,8),(3,5),(3,7),(4,7),(5,6),(5,8),(5,9),(6,9)]; let x : List Int := [2,0,-1,-1,1,3,2,-2,-1,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (16 : Int) ∧ d - a = (57 : Int) ∧ bh 4 = (399 : Int) := by
  decide +kernel
