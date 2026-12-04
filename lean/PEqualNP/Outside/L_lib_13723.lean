import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_13723 :
    let edges : List (Nat × Nat) := [(0,1),(0,6),(2,3),(2,4),(2,6),(2,7),(2,8),(3,6),(3,7),(3,8),(4,6),(4,7),(5,6),(5,7),(6,8),(7,8)]; let x : List Int := [-3,3,2,-1,-1,3,-2,0,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-26 : Int) ∧ d - a = (122 : Int) ∧ bh 4 = (755 : Int) := by
  decide +kernel
