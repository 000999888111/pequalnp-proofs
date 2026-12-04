import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_17488 : (let edges : List (Nat × Nat) := [(0,5),(1,4),(1,7),(1,8),(2,5),(3,6),(3,8),(3,9),(4,5),(4,6),(4,9),(5,8),(6,8),(6,9),(7,8),(7,9),(8,9)]; let x : List Int := [-3,2,1,1,1,3,-2,0,3,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (14 : Int) ∧ d - a = (121 : Int) ∧ bh 3 = (397 : Int)) := by
  decide +kernel
