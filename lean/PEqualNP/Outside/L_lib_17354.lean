import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_17354 :
  let edges : List (Nat × Nat) := [(0,3),(1,4),(1,6),(2,3),(2,6),(3,5),(3,8),(4,5),(5,7)]; let x : List Int := [0,-1,1,3,3,-3,-2,-2,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-18 : Int) ∧ d - a = (116 : Int) ∧ bh 4 = (740 : Int) := by
  decide +kernel
