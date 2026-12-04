import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13359 :
    let edges : List (Nat × Nat) := [(0,1),(0,3),(0,6),(0,7),(1,2),(1,4),(2,3),(2,5),(2,6),(3,6),(3,7),(4,7),(5,6),(5,7)]; let x : List Int := [0,-2,3,1,1,3,-2,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-40 : Int) ∧ d - a = (153 : Int) ∧ bh 3 = (489 : Int) := by
  decide +kernel
