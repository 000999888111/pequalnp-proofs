import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_13686 : (let edges : List (Nat × Nat) := [(0,1),(0,3),(0,4),(0,5),(1,3),(1,5),(1,7),(2,3),(2,5),(2,7),(3,4),(3,5),(4,6)]; let x : List Int := [2,0,-3,2,-3,0,0,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-22 : Int) ∧ d - a = (114 : Int) ∧ bh 3 = (374 : Int)) := by
  decide +kernel
