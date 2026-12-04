import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17391

end PEqualNP.Outside.L_lib_17391

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 16384 in
theorem PEqualNP.Outside.L_lib_17391 :
let edges : List (Nat × Nat) := [(0,5),(0,6),(1,3),(1,4),(1,8),(2,4),(2,5),(2,7),(2,8),(3,4),(3,7),(3,8),(4,5),(4,6),(4,7),(4,8),(4,9),(5,6),(5,7),(5,8),(5,9),(6,7),(6,9),(7,8),(8,9)]; let x : List Int := [-3,1,-2,0,2,1,-3,1,-2,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-38 : Int) ∧ d - a = (229 : Int) ∧ bh 3 = (641 : Int) := by
  decide +kernel
