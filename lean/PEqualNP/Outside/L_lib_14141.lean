import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14141 :
    let edges : List (Nat × Nat) := [(0,2),(0,3),(0,5),(0,6),(0,8),(1,2),(1,3),(1,6),(1,7),(1,9),(2,3),(3,5),(4,6),(4,7),(4,8),(4,9),(5,6),(5,8),(5,9),(6,8),(6,9),(7,8),(7,9),(8,9)]; let x : List Int := [-3,2,3,2,1,0,1,-1,3,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-40 : Int) ∧ d - a = (240 : Int) ∧ bh 2 = (406 : Int) := by
  decide +kernel
