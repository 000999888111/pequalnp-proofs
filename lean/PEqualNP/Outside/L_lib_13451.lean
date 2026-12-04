import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_13451 :
  let edges : List (Nat × Nat) := [(0,1),(0,2),(0,5),(0,7),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(2,3),(2,5),(2,6),(2,7),(2,9),(3,4),(3,5),(3,6),(3,7),(3,8),(4,6),(4,7),(4,8),(4,9),(6,7),(6,8),(6,9),(7,8),(7,9),(8,9)]; let x : List Int := [-2,1,0,1,2,0,-3,-1,2,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-12 : Int) ∧ d - a = (187 : Int) ∧ bh 4 = (643 : Int) := by
  decide +kernel
