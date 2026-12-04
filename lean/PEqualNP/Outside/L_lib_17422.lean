import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_17422 :
  let edges : List (Nat × Nat) := [(0,2),(0,4),(0,5),(0,6),(0,8),(1,2),(1,4),(1,5),(1,9),(2,3),(2,8),(3,4),(3,6),(3,7),(3,8),(4,8),(5,7),(5,9),(6,8),(7,8)]; let x : List Int := [-1,-2,0,3,1,-3,1,-3,2,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (16 : Int) ∧ d - a = (146 : Int) ∧ bh 2 = (247 : Int) := by
  decide +kernel
