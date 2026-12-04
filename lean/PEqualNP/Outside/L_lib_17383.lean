import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_17383 : (let edges : List (Nat × Nat) := [(0,1),(0,4),(0,5),(1,7),(1,8),(2,3),(3,6),(4,5),(4,6),(5,6),(5,7),(5,8),(6,7)]; let x : List Int := [0,-3,-2,-3,1,1,-3,-2,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (44 : Int) ∧ d - a = (63 : Int) ∧ bh 2 = (133 : Int)) := by
  decide +kernel
