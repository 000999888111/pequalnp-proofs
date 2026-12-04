import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13418 :
    let edges : List (Nat × Nat) := [(0,4),(0,6),(0,7),(0,8),(1,4),(1,5),(1,6),(2,5),(2,7),(2,8),(3,5),(3,7),(4,8),(5,8),(6,8)]; let x : List Int := [-1,1,3,2,0,-3,2,-1,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-46 : Int) ∧ d - a = (144 : Int) ∧ bh 2 = (280 : Int) := by
  decide +kernel
