import PEqualNP.Defs

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_17447 :
    let edges : List (Nat × Nat) := [(0,2),(0,3),(0,6),(1,7),(2,6),(2,7),(3,6),(3,7),(3,8),(4,5),(4,7),(4,8),(5,6),(5,7),(7,8)]; let x : List Int := [2,2,-1,0,0,-1,3,-2,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-12 : Int) ∧ d - a = (106 : Int) ∧ bh 3 = (346 : Int) := by
  decide +kernel
