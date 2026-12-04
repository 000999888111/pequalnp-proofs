import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_13475 :
  let edges : List (Nat × Nat) := [(0,2),(0,7),(0,8),(1,2),(1,7),(1,9),(2,4),(2,5),(2,9),(3,4),(3,5),(3,8),(3,9),(4,5),(4,6),(4,8),(4,9),(5,7),(6,8),(7,9)]; let x : List Int := [2,-2,1,-1,-1,0,-2,0,1,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-18 : Int) ∧ d - a = (114 : Int) ∧ bh 2 = (207 : Int) := by
  decide +kernel
