import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17434 :
    let edges : List (Nat × Nat) := [(0,1),(0,4),(0,6),(1,4),(2,3),(2,5),(3,5),(4,5),(6,7),(7,8)]; let x : List Int := [1,3,-1,3,2,3,-2,0,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (36 : Int) ∧ d - a = (56 : Int) ∧ bh 2 = (143 : Int) := by
  decide +kernel
