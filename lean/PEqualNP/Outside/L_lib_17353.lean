import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_17353 :
  let edges : List (Nat × Nat) := [(0,1),(0,9),(1,3),(1,4),(1,6),(1,7),(2,4),(2,5),(2,6),(3,5),(3,6),(3,9),(4,8),(5,6),(6,9),(8,9)]; let x : List Int := [2,-2,-3,-3,-1,0,-1,0,-2,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (50 : Int) ∧ d - a = (73 : Int) ∧ bh 3 = (261 : Int) := by
  decide +kernel
