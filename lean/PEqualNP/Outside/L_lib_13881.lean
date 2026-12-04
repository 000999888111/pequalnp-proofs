import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13881 :
    let edges : List (Nat × Nat) := [(0,1),(0,5),(0,7),(0,8),(1,2),(1,3),(1,6),(1,7),(2,4),(2,5),(2,7),(3,6),(4,7),(5,6),(6,7),(6,8)]; let x : List Int := [-1,0,-1,-3,-2,-1,-1,2,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-8 : Int) ∧ d - a = (72 : Int) ∧ bh 2 = (146 : Int) := by
  decide +kernel
