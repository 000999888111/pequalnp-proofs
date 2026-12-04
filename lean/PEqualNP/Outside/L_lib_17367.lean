import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17367

end PEqualNP.Outside.L_lib_17367

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 16384 in
theorem PEqualNP.Outside.L_lib_17367 :
let edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,8),(1,3),(1,4),(1,6),(1,8),(2,8),(3,5),(3,6),(3,7),(4,7),(5,7),(5,8),(6,7),(6,8)]; let x : List Int := [0,-3,-1,-1,-2,0,1,0,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (22 : Int) ∧ d - a = (67 : Int) ∧ bh 2 = (105 : Int) := by
  decide +kernel
