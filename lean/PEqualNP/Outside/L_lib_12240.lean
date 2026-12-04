import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_12240 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,4),(0,6),(0,7),(1,4),(1,6),(1,7),(1,8),(1,9),(2,4),(2,5),(2,7),(2,9),(3,4),(3,5),(3,6),(3,7),(3,9),(4,6),(4,7),(4,8),(5,6),(5,8),(5,9),(6,7),(6,8),(6,9),(7,9),(8,9)]; let x : List Int := [1,-3,0,2,-2,2,-3,2,-1,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (0 : Int) ∧ d - a = (244 : Int) ∧ bh 2 = (355 : Int) := by
  decide +kernel
