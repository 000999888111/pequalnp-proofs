import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12260 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,6),(1,4),(1,5),(1,6),(2,3),(2,5),(2,7),(3,5),(4,5),(4,7),(5,7)]; let x : List Int := [2,-1,-3,3,1,3,-1,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-40 : Int) ∧ d - a = (163 : Int) ∧ bh 4 = (808 : Int) := by
  decide +kernel
