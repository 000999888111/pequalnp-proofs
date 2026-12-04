import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_17429 :
  let edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,5),(0,7),(1,2),(1,3),(1,4),(1,5),(2,3),(3,5),(3,6),(3,7),(4,5),(5,7),(6,7)]; let x : List Int := [-1,-3,3,0,2,-1,0,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-22 : Int) ∧ d - a = (116 : Int) ∧ bh 2 = (213 : Int) := by
  decide +kernel
