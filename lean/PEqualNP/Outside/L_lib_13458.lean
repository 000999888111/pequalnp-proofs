import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_13458 :
    let edges : List (Nat × Nat) := [(0,2),(0,3),(0,4),(0,5),(0,8),(1,2),(1,4),(1,5),(1,7),(2,4),(2,6),(2,7),(3,4),(3,7),(4,6),(4,7),(4,8),(5,6),(5,8),(6,8),(7,8)]; let x : List Int := [-1,3,-3,-3,1,3,0,0,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (16 : Int) ∧ d - a = (185 : Int) ∧ bh 2 = (310 : Int) := by
  decide +kernel
