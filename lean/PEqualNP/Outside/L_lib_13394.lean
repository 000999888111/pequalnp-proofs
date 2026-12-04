import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13394 :
    let edges : List (Nat × Nat) := [(0,6),(1,4),(1,7),(2,5),(3,6),(3,8),(4,6),(4,7),(4,8),(5,8),(5,9),(7,8),(8,9)]; let x : List Int := [-2,0,3,3,-2,0,1,2,-2,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-26 : Int) ∧ d - a = (110 : Int) ∧ bh 4 = (728 : Int) := by
  decide +kernel
