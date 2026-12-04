import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13402 :
    let edges : List (Nat × Nat) := [(0,1),(0,6),(0,7),(1,2),(2,6),(2,9),(3,4),(3,6),(5,9),(6,8)]; let x : List Int := [-3,0,0,-2,-2,3,0,3,2,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-22 : Int) ∧ d - a = (91 : Int) ∧ bh 4 = (802 : Int) := by
  decide +kernel
