import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_17463 : (let edges : List (Nat × Nat) := [(0,4),(0,6),(0,7),(1,4),(1,6),(1,8),(2,4),(2,5),(2,7),(2,8),(3,4),(3,8),(4,6),(4,8)]; let x : List Int := [-2,-2,-3,3,-3,3,-2,2,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (24 : Int) ∧ d - a = (141 : Int) ∧ bh 2 = (276 : Int)) := by
  decide +kernel
