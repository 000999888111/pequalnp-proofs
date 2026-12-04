import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_13318 :
  let edges : List (Nat × Nat) := [(0,1),(0,2),(0,4),(0,6),(0,7),(1,2),(1,4),(1,7),(2,4),(2,6),(3,4),(3,6),(3,7),(4,5),(4,6),(5,7),(6,7)]; let x : List Int := [0,0,2,-2,0,-3,3,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-8 : Int) ∧ d - a = (119 : Int) ∧ bh 3 = (375 : Int) := by
  decide +kernel
