import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12997 :
    let edges : List (Nat × Nat) := [(0,3),(0,5),(0,7),(1,4),(1,5),(2,3),(2,6),(2,7),(3,4),(3,7),(4,5),(4,6),(4,7),(5,6),(5,7)]; let x : List Int := [3,2,3,-1,1,-2,3,-3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-46 : Int) ∧ d - a = (209 : Int) ∧ bh 4 = (1037 : Int) := by
  decide +kernel
