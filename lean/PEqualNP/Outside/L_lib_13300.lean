import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_13300 :
  let edges : List (Nat × Nat) := [(0,4),(0,5),(0,7),(0,8),(1,3),(1,6),(1,7),(2,5),(2,6),(3,4),(3,5),(3,6),(4,6),(4,7),(5,6),(6,8)]; let x : List Int := [-3,-2,2,1,-3,1,-3,-3,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (74 : Int) ∧ d - a = (109 : Int) ∧ bh 3 = (337 : Int) := by
  decide +kernel
