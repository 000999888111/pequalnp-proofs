import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17394 :
    let edges : List (Nat × Nat) := [(0,2),(0,4),(0,5),(0,6),(0,8),(1,4),(2,4),(2,6),(2,9),(3,4),(3,5),(3,7),(4,6),(5,7),(5,8),(6,7),(6,9),(7,9)]; let x : List Int := [1,-1,-3,-2,2,-1,-2,1,-1,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-50 : Int) ∧ d - a = (166 : Int) ∧ bh 2 = (306 : Int) := by
  decide +kernel
