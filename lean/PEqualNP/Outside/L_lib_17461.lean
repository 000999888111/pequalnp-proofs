import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_17461 : (let edges : List (Nat × Nat) := [(0,2),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,9),(2,6),(2,8),(2,9),(3,7),(3,8),(3,9),(4,6),(4,7),(4,8),(5,6),(5,7),(6,7),(7,8),(7,9),(8,9)]; let x : List Int := [-2,3,1,-3,2,-2,-2,-3,-3,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (16 : Int) ∧ d - a = (308 : Int) ∧ bh 2 = (454 : Int)) := by
  decide +kernel
