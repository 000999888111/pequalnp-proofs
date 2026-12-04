import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_12268 :
    let edges : List (Nat × Nat) := [(0,5),(0,6),(0,8),(1,2),(1,7),(2,4),(2,7),(3,5),(3,7),(4,5),(4,8),(6,8),(7,8)]; let x : List Int := [2,1,2,-2,-1,-2,-1,-3,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-24 : Int) ∧ d - a = (147 : Int) ∧ bh 4 = (774 : Int) := by
  decide +kernel
