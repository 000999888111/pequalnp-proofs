import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_17390 : (let edges : List (Nat × Nat) := [(0,1),(0,2),(0,5),(1,6),(2,5),(2,9),(3,6),(3,7),(4,6),(5,8),(6,8)]; let x : List Int := [0,-2,-1,2,-1,-3,-2,-3,-2,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (18 : Int) ∧ d - a = (62 : Int) ∧ bh 4 = (548 : Int)) := by
  decide +kernel
