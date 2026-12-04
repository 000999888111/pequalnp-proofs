import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_12265 :
  let edges : List (Nat × Nat) := [(0,1),(0,2),(0,4),(0,5),(0,7),(1,2),(1,5),(1,6),(2,4),(2,5),(2,6),(2,7),(3,4),(3,5),(4,6),(4,7),(5,6),(6,7)]; let x : List Int := [2,-3,-3,3,0,3,-2,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-18 : Int) ∧ d - a = (247 : Int) ∧ bh 4 = (1096 : Int) := by
  decide +kernel
