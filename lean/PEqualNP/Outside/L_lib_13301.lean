import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13301 :
    let edges : List (Nat × Nat) := [(0,5),(0,7),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(2,3),(2,4),(3,7),(4,8),(5,7),(5,9),(6,9)]; let x : List Int := [-1,-2,0,2,-3,2,0,-3,2,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-30 : Int) ∧ d - a = (157 : Int) ∧ bh 4 = (787 : Int) := by
  decide +kernel
