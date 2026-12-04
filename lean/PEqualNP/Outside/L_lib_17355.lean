import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_17355 :
  let edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,7),(1,4),(1,7),(1,8),(2,8),(3,6),(3,8),(4,8),(5,6),(5,7),(5,8)]; let x : List Int := [2,-1,-1,-3,0,-1,2,3,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-60 : Int) ∧ d - a = (167 : Int) ∧ bh 4 = (842 : Int) := by
  decide +kernel
