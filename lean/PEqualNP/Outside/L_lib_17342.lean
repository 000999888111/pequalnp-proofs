import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_17342 :
  let edges : List (Nat × Nat) := [(0,1),(0,3),(0,4),(1,3),(1,5),(1,7),(2,3),(2,4),(2,5),(2,6),(2,7),(3,5),(4,6),(4,7)]; let x : List Int := [2,2,-3,-3,0,-1,-2,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (20 : Int) ∧ d - a = (103 : Int) ∧ bh 3 = (319 : Int) := by
  decide +kernel
