import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_17396 : (let edges : List (Nat × Nat) := [(0,3),(0,5),(0,6),(0,8),(1,2),(1,3),(1,5),(1,6),(1,7),(2,5),(2,6),(3,4),(3,5),(3,7),(3,8),(4,5)]; let x : List Int := [-2,1,3,-1,3,-1,2,-3,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-4 : Int) ∧ d - a = (113 : Int) ∧ bh 3 = (433 : Int)) := by
  decide +kernel
