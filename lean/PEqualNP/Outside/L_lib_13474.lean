import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_13474 :
  let edges : List (Nat × Nat) := [(0,2),(0,3),(0,4),(0,5),(0,8),(1,4),(1,5),(1,6),(1,7),(1,8),(2,3),(2,4),(2,5),(2,7),(3,5),(3,7),(4,5),(4,7),(5,6),(5,8)]; let x : List Int := [-2,-2,-1,-1,0,3,3,2,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-34 : Int) ∧ d - a = (183 : Int) ∧ bh 4 = (780 : Int) := by
  decide +kernel
