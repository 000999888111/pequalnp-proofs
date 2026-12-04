import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17362

end PEqualNP.Outside.L_lib_17362

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 16384 in
theorem PEqualNP.Outside.L_lib_17362 :
let edges : List (Nat × Nat) := [(0,2),(0,3),(0,4),(0,6),(0,7),(1,3),(1,5),(1,7),(2,3),(2,5),(2,6),(2,7),(2,8),(3,6),(3,7),(3,8),(4,5),(5,6),(5,8),(6,8),(7,8)]; let x : List Int := [2,-1,0,-2,-2,3,2,3,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-48 : Int) ∧ d - a = (233 : Int) ∧ bh 4 = (962 : Int) := by
  decide +kernel
