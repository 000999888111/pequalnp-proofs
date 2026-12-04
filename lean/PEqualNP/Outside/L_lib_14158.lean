import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14158 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,4),(0,5),(0,8),(2,4),(3,4),(4,6),(5,6),(5,7),(5,9),(6,8),(6,9),(7,8),(7,9)]; let x : List Int := [2,-2,-1,-3,2,0,-3,2,-1,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-40 : Int) ∧ d - a = (169 : Int) ∧ bh 3 = (609 : Int) := by
  decide +kernel
