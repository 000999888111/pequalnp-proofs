import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_13698

end PEqualNP.Outside.L_lib_13698

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 16384 in
theorem PEqualNP.Outside.L_lib_13698 :
let edges : List (Nat × Nat) := [(0,1),(0,4),(0,6),(1,3),(1,5),(2,5),(3,5),(4,6),(4,7)]; let x : List Int := [-2,-1,-2,-2,-1,1,3,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-16 : Int) ∧ d - a = (67 : Int) ∧ bh 3 = (291 : Int) := by
  decide +kernel
