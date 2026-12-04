import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_13343 :
    let edges : List (Nat × Nat) := [(0,2),(0,7),(0,8),(1,3),(1,5),(1,6),(1,9),(2,9),(3,5),(3,7),(4,7),(6,9)]; let x : List Int := [3,-3,2,-1,2,3,3,-3,-2,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-56 : Int) ∧ d - a = (204 : Int) ∧ bh 4 = (1257 : Int) := by
  decide +kernel
