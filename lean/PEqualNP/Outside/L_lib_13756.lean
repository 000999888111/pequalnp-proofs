import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_13756 : (let edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,8),(1,3),(1,4),(1,5),(1,9),(2,4),(2,5),(2,6),(2,8),(3,5),(3,6),(3,7),(3,9),(5,6),(5,8),(6,8),(6,9),(7,9)]; let x : List Int := [1,1,3,-2,-2,1,-2,1,-1,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-32 : Int) ∧ d - a = (156 : Int) ∧ bh 2 = (266 : Int)) := by
  decide +kernel
