import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_13695 :
    let edges : List (Nat × Nat) := [(0,3),(0,6),(0,8),(1,2),(1,4),(1,5),(2,4),(2,5),(2,6),(2,8),(3,6),(3,7),(4,7),(5,6),(5,8),(6,7),(6,8)]; let x : List Int := [1,2,2,1,-3,2,2,0,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (68 : Int) ∧ d - a = (73 : Int) ∧ bh 2 = (113 : Int) := by
  decide +kernel
