import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13020 :
    let edges : List (Nat × Nat) := [(0,1),(0,4),(0,9),(1,7),(2,6),(2,7),(3,5),(3,7),(4,7),(4,8),(5,7),(5,8),(8,9)]; let x : List Int := [1,-1,0,3,-1,3,-2,-3,3,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-14 : Int) ∧ d - a = (151 : Int) ∧ bh 2 = (306 : Int) := by
  decide +kernel
