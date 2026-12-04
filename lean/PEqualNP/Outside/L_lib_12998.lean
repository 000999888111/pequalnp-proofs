import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12998 :
    let edges : List (Nat × Nat) := [(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,6),(1,7),(2,4),(2,7),(2,9),(3,4),(3,6),(3,9),(4,8),(5,6),(5,8),(6,8),(8,9)]; let x : List Int := [1,-1,3,1,-3,0,3,0,-1,-3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-40 : Int) ∧ d - a = (209 : Int) ∧ bh 4 = (929 : Int) := by
  decide +kernel
