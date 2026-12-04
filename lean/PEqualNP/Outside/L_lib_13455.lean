import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_13455 :
    let edges : List (Nat × Nat) := [(0,4),(0,5),(0,6),(1,2),(1,6),(1,7),(3,5),(3,7)]; let x : List Int := [-2,-2,-1,1,2,3,-2,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (0 : Int) ∧ d - a = (75 : Int) ∧ bh 3 = (363 : Int) := by
  decide +kernel
