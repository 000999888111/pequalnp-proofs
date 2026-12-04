import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_12131 :
  let edges : List (Nat × Nat) := [(0,2),(0,3),(0,5),(0,7),(0,8),(1,2),(1,9),(2,5),(2,7),(2,8),(3,6),(4,5),(4,7),(5,6),(5,7),(6,7),(6,8),(6,9),(7,8),(7,9)]; let x : List Int := [-1,-2,1,-2,-2,-2,0,0,3,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (2 : Int) ∧ d - a = (91 : Int) ∧ bh 2 = (173 : Int) := by
  decide +kernel
