import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_12138 :
  let edges : List (Nat × Nat) := [(0,3),(0,6),(1,2),(1,8),(2,6),(3,7),(4,5),(4,6)]; let x : List Int := [-1,-2,-3,1,2,-1,2,3,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-8 : Int) ∧ d - a = (77 : Int) ∧ bh 3 = (429 : Int) := by
  decide +kernel
