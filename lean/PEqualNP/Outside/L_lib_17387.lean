import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17387 :
    let edges : List (Nat × Nat) := [(0,6),(0,7),(1,2),(1,6),(1,7),(2,4),(2,5),(2,8),(3,5),(5,6),(5,7),(5,8),(7,8)]; let x : List Int := [-1,-3,1,-1,1,3,2,-2,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (4 : Int) ∧ d - a = (116 : Int) ∧ bh 3 = (380 : Int) := by
  decide +kernel
