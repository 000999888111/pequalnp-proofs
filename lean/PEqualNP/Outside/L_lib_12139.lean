import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_12139 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,6),(0,7),(0,9),(1,2),(1,4),(1,8),(1,9),(2,4),(2,5),(2,6),(2,8),(2,9),(3,4),(3,7),(3,8),(3,9),(4,7),(5,6),(5,7),(5,8),(6,9),(7,9),(8,9)]; let x : List Int := [0,-1,1,3,0,-1,-3,1,-1,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-4 : Int) ∧ d - a = (139 : Int) ∧ bh 4 = (556 : Int) := by
  decide +kernel
