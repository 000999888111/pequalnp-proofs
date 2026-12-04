import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_12956 :
    let edges : List (Nat × Nat) := [(0,2),(0,4),(0,5),(1,3),(1,7),(2,3),(2,5),(3,6),(3,7),(4,6),(4,7),(5,6),(6,7)]; let x : List Int := [-3,-1,3,2,-1,-3,1,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-6 : Int) ∧ d - a = (116 : Int) ∧ bh 4 = (659 : Int) := by
  decide +kernel
