import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17411

end PEqualNP.Outside.L_lib_17411

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 16384 in
theorem PEqualNP.Outside.L_lib_17411 :
let edges : List (Nat × Nat) := [(0,1),(0,2),(0,5),(0,6),(0,7),(0,8),(1,2),(1,3),(1,4),(1,6),(2,3),(2,4),(2,5),(2,7),(3,4),(3,5),(3,6),(3,7),(3,8),(4,5),(4,6),(5,6),(5,7),(5,8),(6,7),(6,8),(7,8)]; let x : List Int := [-2,1,1,-2,0,-3,-3,-3,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (16 : Int) ∧ d - a = (272 : Int) ∧ bh 3 = (608 : Int) := by
  decide +kernel
