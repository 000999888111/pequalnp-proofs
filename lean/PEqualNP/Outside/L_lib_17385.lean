import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17385 :
    let edges : List (Nat × Nat) := [(0,2),(0,5),(0,6),(0,7),(1,3),(2,5),(2,6),(2,7),(3,5),(3,6),(4,8),(5,7),(5,8),(6,7),(7,8)]; let x : List Int := [-1,-2,-2,2,-1,-3,-2,0,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (6 : Int) ∧ d - a = (92 : Int) ∧ bh 3 = (296 : Int) := by
  decide +kernel
