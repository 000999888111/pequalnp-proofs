import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17494

end PEqualNP.Outside.L_lib_17494

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 16384 in
theorem PEqualNP.Outside.L_lib_17494 :
let edges : List (Nat × Nat) := [(0,2),(0,3),(0,5),(1,2),(1,3),(1,4),(1,6),(2,4),(2,5),(2,7),(3,6),(3,7),(4,5),(4,7),(5,7)]; let x : List Int := [-3,-2,1,-1,1,2,0,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-18 : Int) ∧ d - a = (106 : Int) ∧ bh 3 = (334 : Int) := by
  decide +kernel
