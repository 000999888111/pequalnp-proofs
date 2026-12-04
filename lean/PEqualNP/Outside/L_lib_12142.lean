import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_12142 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,7),(1,3),(1,6),(1,7),(2,7),(3,4),(4,5),(5,6),(5,7),(6,7)]; let x : List Int := [2,0,2,3,-3,0,-2,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (2 : Int) ∧ d - a = (79 : Int) ∧ bh 4 = (523 : Int) := by
  decide +kernel
